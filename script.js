const patternInput = document.getElementById('patternInput');
const buildBtn = document.getElementById('buildBtn');
const loadExampleBtn = document.getElementById('loadExample');
const streamInput = document.getElementById('streamInput');
const charInput = document.getElementById('charInput');
const runBtn = document.getElementById('runBtn');
const stepBtn = document.getElementById('stepBtn');
const stats = document.getElementById('stats');
const graph = document.getElementById('graph');
const searchGraph = document.getElementById('searchGraph');
const buildTrace = document.getElementById('buildTrace');
const searchTrace = document.getElementById('searchTrace');
const streamSummary = document.getElementById('streamSummary');

let automaton = null;
let buildTimer = null;
let searchTimer = null;
let activeBuildSteps = [];
let activeSearchSteps = [];
let activeSearchStream = '';

function normalizePatterns(raw) {
  return Array.from(
    new Set(
      raw
        .split(/[,\s]+/)
        .map((value) => value.trim().toLowerCase())
        .filter(Boolean)
    )
  );
}

function createNode(char = '', id = 0) {
  return {
    id,
    char,
    children: {},
    fail: 0,
    output: [],
  };
}

function createBuildSteps(patterns) {
  const steps = [];
  const state = {
    root: createNode('', 0),
    nodes: [],
    queue: [],
  };
  state.nodes.push(state.root);

  steps.push({
    phase: 'start',
    message: 'Start building the trie from the supplied patterns.',
    nodeId: 0,
  });

  patterns.forEach((pattern) => {
    let currentId = 0;
    for (const ch of pattern) {
      const parent = state.nodes[currentId];
      const existingChild = parent.children[ch];
      if (!existingChild) {
        const child = createNode(ch, state.nodes.length);
        parent.children[ch] = child;
        state.nodes.push(child);
        steps.push({
          phase: 'insert',
          message: `Insert "${ch}" while adding "${pattern}".`,
          pattern,
          parentId: currentId,
          nodeId: child.id,
          char: ch,
        });
      } else {
        steps.push({
          phase: 'follow',
          message: `Follow the existing edge for "${ch}" while adding "${pattern}".`,
          pattern,
          parentId: currentId,
          nodeId: existingChild.id,
          char: ch,
        });
      }
      currentId = parent.children[ch].id;
    }

    const terminal = state.nodes[currentId];
    terminal.output.push(pattern);
    steps.push({
      phase: 'output',
      message: `Mark "${pattern}" as a terminal match at this node.`,
      pattern,
      nodeId: terminal.id,
    });
  });

  for (const ch of Object.keys(state.root.children)) {
    const child = state.root.children[ch];
    child.fail = 0;
    state.queue.push(child.id);
    steps.push({
      phase: 'root-fail',
      message: `Set the failure link of "${ch}" to the root.`,
      nodeId: child.id,
      targetId: 0,
      char: ch,
    });
  }

  while (state.queue.length) {
    const nodeId = state.queue.shift();
    const node = state.nodes[nodeId];
    for (const [ch, child] of Object.entries(node.children)) {
      let fail = node.fail;
      while (fail && !state.nodes[fail].children[ch]) {
        fail = state.nodes[fail].fail;
      }

      const targetId = state.nodes[fail].children[ch] ? state.nodes[fail].children[ch].id : 0;
      child.fail = targetId;
      child.output = Array.from(new Set([...child.output, ...state.nodes[targetId].output]));
      steps.push({
        phase: 'fail',
        message: `Set the failure link of "${child.char}" to ${targetId === 0 ? 'root' : `state ${targetId}`}.`,
        parentId: nodeId,
        nodeId: child.id,
        targetId,
        char: ch,
      });
      state.queue.push(child.id);
    }
  }

  return steps;
}

function applyBuildStep(step, state) {
  switch (step.phase) {
    case 'insert': {
      const parent = state.nodes[step.parentId];
      if (!parent.children[step.char]) {
        const child = createNode(step.char, state.nodes.length);
        parent.children[step.char] = child;
        state.nodes.push(child);
      }
      break;
    }
    case 'output': {
      state.nodes[step.nodeId].output.push(step.pattern);
      break;
    }
    case 'root-fail': {
      state.nodes[step.nodeId].fail = 0;
      break;
    }
    case 'fail': {
      const child = state.nodes[step.nodeId];
      child.fail = step.targetId;
      child.output = Array.from(new Set([...child.output, ...state.nodes[step.targetId].output]));
      break;
    }
    default:
      break;
  }
}

function renderAutomatonToSvg(svg, nextAutomaton, highlightStep = null) {
  if (!svg || !nextAutomaton) return;

  const { root, nodes } = nextAutomaton;
  const levels = new Map();
  const queue = [{ node: root, depth: 0 }];

  while (queue.length) {
    const { node, depth } = queue.shift();
    if (!levels.has(depth)) {
      levels.set(depth, []);
    }
    levels.get(depth).push(node);
    for (const child of Object.values(node.children)) {
      queue.push({ node: child, depth: depth + 1 });
    }
  }

  const maxDepth = Math.max(0, ...Array.from(levels.keys()));
  const maxLevelSize = Math.max(1, ...Array.from(levels.values(), (levelNodes) => levelNodes.length));
  const depthSpacing = Math.max(72, Math.min(90, 760 / Math.max(2, maxDepth + 1)));
  const nodeSpacing = Math.max(44, Math.min(68, 560 / maxLevelSize));
  const width = Math.max(800, Math.max(1, nodes.length) * 44 + 140);
  const height = (maxDepth + 1) * depthSpacing + 120;
  svg.setAttribute('viewBox', `0 0 ${width} ${height}`);
  svg.setAttribute('preserveAspectRatio', 'xMinYMin meet');
  svg.style.width = `${width}px`;
  svg.style.height = `${height}px`;
  svg.innerHTML = '';

  const defs = document.createElementNS('http://www.w3.org/2000/svg', 'defs');
  defs.innerHTML = `
    <marker id="arrow" markerWidth="8" markerHeight="8" refX="6" refY="3" orient="auto" markerUnits="strokeWidth">
      <path d="M0,0 L0,6 L6,3 z" fill="#7dd3fc"></path>
    </marker>
  `;
  svg.appendChild(defs);

  const positions = new Map();
  levels.forEach((levelNodes, depth) => {
    const startX = width / 2 - ((levelNodes.length - 1) * nodeSpacing) / 2;
    levelNodes.forEach((node, index) => {
      positions.set(node.id, {
        x: startX + index * nodeSpacing,
        y: 60 + depth * depthSpacing,
      });
    });
  });

  const linkColor = '#38bdf8';
  const failColor = '#f43f5e';
  const activeColor = '#fbbf24';
  const matchedColor = '#22c55e';
  const highlightIds = new Set();
  const matchedIds = new Set(highlightStep?.matchedNodeIds || []);

  if (highlightStep?.phase === 'search') {
    if (highlightStep.fromState != null) {
      highlightIds.add(highlightStep.fromState);
    }
    if (highlightStep.transitionFrom != null) {
      highlightIds.add(highlightStep.transitionFrom);
    }
    if (highlightStep.toState != null) {
      highlightIds.add(highlightStep.toState);
    }
    (highlightStep.fallbackStates || []).forEach((id) => highlightIds.add(id));
  } else {
    [highlightStep?.parentId, highlightStep?.nodeId, highlightStep?.targetId].filter(Boolean).forEach((id) => highlightIds.add(id));
  }

  for (const node of nodes) {
    for (const child of Object.values(node.children)) {
      const from = positions.get(node.id);
      const to = positions.get(child.id);
      const isTransitionEdge = highlightStep?.phase === 'search' && highlightStep.transitionFrom === node.id && highlightStep.toState === child.id;
      const isFallbackEdge = highlightStep?.phase === 'search' && (highlightStep.fallbackEdges || []).some((edge) => edge.from === node.id && edge.to === child.id);
      const line = document.createElementNS('http://www.w3.org/2000/svg', 'line');
      line.setAttribute('x1', from.x);
      line.setAttribute('y1', from.y + 16);
      line.setAttribute('x2', to.x);
      line.setAttribute('y2', to.y - 16);
      line.setAttribute('stroke', isTransitionEdge ? activeColor : isFallbackEdge ? failColor : highlightIds.has(node.id) || highlightIds.has(child.id) ? activeColor : linkColor);
      line.setAttribute('stroke-width', '2');
      line.setAttribute('marker-end', 'url(#arrow)');
      svg.appendChild(line);

      const label = document.createElementNS('http://www.w3.org/2000/svg', 'text');
      label.setAttribute('x', (from.x + to.x) / 2);
      label.setAttribute('y', (from.y + to.y) / 2 - 6);
      label.setAttribute('text-anchor', 'middle');
      label.setAttribute('fill', '#f8fafc');
      label.setAttribute('font-size', '12');
      label.textContent = child.char;
      svg.appendChild(label);
    }

    const from = positions.get(node.id);
    const failNode = nodes[node.fail];
    if (node.id !== 0 && failNode) {
      const to = positions.get(failNode.id);
      const line = document.createElementNS('http://www.w3.org/2000/svg', 'line');
      line.setAttribute('x1', from.x + 10);
      line.setAttribute('y1', from.y + 10);
      line.setAttribute('x2', to.x - 10);
      line.setAttribute('y2', to.y - 10);
      line.setAttribute('stroke', highlightStep?.phase === 'fail' && (node.id === highlightStep.nodeId || failNode.id === highlightStep.targetId) ? activeColor : highlightStep?.phase === 'search' && (node.id === highlightStep.fromState || node.id === highlightStep.toState) ? activeColor : failColor);
      line.setAttribute('stroke-width', '2');
      line.setAttribute('stroke-dasharray', '6 4');
      svg.appendChild(line);
    }
  }

  for (const node of nodes) {
    const pos = positions.get(node.id);
    const circle = document.createElementNS('http://www.w3.org/2000/svg', 'circle');
    circle.setAttribute('cx', pos.x);
    circle.setAttribute('cy', pos.y);
    circle.setAttribute('r', node.output.length ? 23 : 18);
    const isMatchedNode = matchedIds.has(node.id);
    circle.setAttribute('fill', node.id === 0 ? '#0f172a' : isMatchedNode ? matchedColor : node.output.length ? '#2563eb' : '#1e293b');
    circle.setAttribute('stroke', highlightIds.has(node.id) ? activeColor : isMatchedNode ? '#86efac' : node.output.length ? '#7dd3fc' : '#475569');
    circle.setAttribute('stroke-width', '2');
    svg.appendChild(circle);

    const label = document.createElementNS('http://www.w3.org/2000/svg', 'text');
    label.setAttribute('x', pos.x);
    label.setAttribute('y', pos.y + 4);
    label.setAttribute('text-anchor', 'middle');
    label.setAttribute('fill', '#f8fafc');
    label.setAttribute('font-size', '13');
    label.setAttribute('font-weight', '700');
    label.textContent = node.id === 0 ? 'root' : node.char;
    svg.appendChild(label);

    if (node.output.length) {
      const tag = document.createElementNS('http://www.w3.org/2000/svg', 'text');
      tag.setAttribute('x', pos.x);
      tag.setAttribute('y', pos.y + 40);
      tag.setAttribute('text-anchor', 'middle');
      tag.setAttribute('fill', '#7dd3fc');
      tag.setAttribute('font-size', '11');
      tag.textContent = node.output.join(', ');
      svg.appendChild(tag);
    }
  }

  stats.innerHTML = `
    <span class="stat-chip">States: ${nodes.length}</span>
    <span class="stat-chip">Patterns: ${normalizePatterns(patternInput.value).length}</span>
    <span class="stat-chip">Edges: ${nodes.reduce((total, node) => total + Object.keys(node.children).length, 0)}</span>
  `;
}

function renderAutomaton(nextAutomaton, highlightStep = null) {
  renderAutomatonToSvg(graph, nextAutomaton, highlightStep);
}

function renderSearchGraph(nextAutomaton, highlightStep = null) {
  renderAutomatonToSvg(searchGraph, nextAutomaton, highlightStep);
}

function renderBuildTrace(steps, currentIndex) {
  buildTrace.innerHTML = '';
  if (!steps.length) {
    buildTrace.innerHTML = '<div class="trace-step muted">No build steps yet.</div>';
    return;
  }

  const title = document.createElement('div');
  title.className = 'trace-step';
  title.innerHTML = `<div class="trace-title"><span>Build trace</span><span>${Math.max(0, currentIndex + 1)}/${steps.length}</span></div>`;
  buildTrace.appendChild(title);

  steps.forEach((step, index) => {
    const card = document.createElement('button');
    card.type = 'button';
    card.className = `trace-step ${index < currentIndex ? 'done' : index === currentIndex ? 'active' : ''}`;
    card.innerHTML = `
      <div class="trace-title"><span>${step.phase.toUpperCase()}</span><span>${index + 1}</span></div>
      <div>${step.message}</div>
    `;
    card.addEventListener('click', () => jumpToBuildStep(index));
    buildTrace.appendChild(card);
  });
}

function renderSearchTrace(steps, currentIndex) {
  searchTrace.innerHTML = '';
  if (!steps.length) {
    searchTrace.innerHTML = '<div class="trace-step muted">No search steps yet.</div>';
    return;
  }

  const title = document.createElement('div');
  title.className = 'trace-step';
  title.innerHTML = `<div class="trace-title"><span>Search trace</span><span>${Math.max(0, currentIndex + 1)}/${steps.length}</span></div>`;
  searchTrace.appendChild(title);

  steps.forEach((step, index) => {
    const card = document.createElement('button');
    card.type = 'button';
    card.className = `trace-step ${index < currentIndex ? 'done' : index === currentIndex ? 'active' : ''}`;
    card.innerHTML = `
      <div class="trace-title"><span>Char ${step.char}</span><span>${index + 1}</span></div>
      <div>State ${step.state}</div>
      <div class="muted">${step.matched.length ? `${step.matched.join(', ')}` : 'No matches'}</div>
    `;
    card.addEventListener('click', () => jumpToSearchStep(index));
    searchTrace.appendChild(card);
  });
}

function renderStreamSteps(steps, stream, matches) {
  streamSummary.innerHTML = `
    <strong>Stream:</strong> ${stream || '—'}<br />
    <strong>Matches:</strong> ${matches.length ? matches.join(', ') : 'none'}
  `;
}

function replaySearchToStep(steps, targetIndex) {
  if (!steps.length) {
    renderSearchTrace([], -1);
    renderStreamSteps([], '', []);
    return;
  }

  const visibleSteps = steps.slice(0, targetIndex + 1);
  const matches = Array.from(new Set(visibleSteps.flatMap((step) => step.matched)));
  const highlightStep = visibleSteps.length
    ? {
        phase: 'search',
        fromState: visibleSteps[visibleSteps.length - 1].fromState,
        toState: visibleSteps[visibleSteps.length - 1].state,
        char: visibleSteps[visibleSteps.length - 1].char,
      }
    : null;

  renderSearchTrace(steps, targetIndex);
  renderStreamSteps(visibleSteps, activeSearchStream, matches);
  renderAutomaton(automaton, highlightStep);
  renderSearchGraph(automaton, highlightStep);
}

function playSearchAnimation(steps, stream) {
  activeSearchSteps = steps;
  activeSearchStream = stream;
  clearTimeout(searchTimer);
  let stepIndex = 0;

  const advance = () => {
    if (stepIndex >= steps.length) {
      renderSearchTrace(steps, steps.length - 1);
      renderStreamSteps(steps, stream, Array.from(new Set(steps.flatMap((step) => step.matched))));
      return;
    }

    const currentStep = steps[stepIndex];
    const visibleSteps = steps.slice(0, stepIndex + 1);
    const matches = Array.from(new Set(visibleSteps.flatMap((step) => step.matched)));
    renderSearchTrace(steps, stepIndex);
    renderStreamSteps(visibleSteps, stream, matches);
    renderAutomaton(automaton, {
      phase: 'search',
      fromState: currentStep.fromState,
      toState: currentStep.state,
      char: currentStep.char,
    });
    renderSearchGraph(automaton, {
      phase: 'search',
      transitionFrom: currentStep.transitionFrom,
      toState: currentStep.state,
      fallbackStates: currentStep.fallbackStates,
      fallbackEdges: currentStep.fallbackEdges,
      matchedNodeIds: currentStep.matchedNodeIds,
    });

    stepIndex += 1;
    searchTimer = window.setTimeout(advance, 700);
  };

  advance();
}

function jumpToSearchStep(targetIndex) {
  if (!activeSearchSteps.length) {
    return;
  }

  clearTimeout(searchTimer);
  replaySearchToStep(activeSearchSteps, targetIndex);
}

function runStream() {
  if (!automaton) {
    streamSummary.innerHTML = '<span class="muted">Build the automaton first.</span>';
    return;
  }

  const stream = streamInput.value.trim().toLowerCase();
  if (!stream) {
    renderSearchTrace([], -1);
    renderStreamSteps([], '', []);
    return;
  }

  const steps = [];
  const matches = [];
  let state = 0;

  for (const ch of stream) {
    const fromState = state;
    const fallbackStates = [];
    const fallbackEdges = [];
    let currentState = state;

    while (currentState && !automaton.nodes[currentState].children[ch]) {
      const nextState = automaton.nodes[currentState].fail;
      fallbackStates.push(currentState);
      fallbackEdges.push({ from: currentState, to: nextState });
      currentState = nextState;
    }

    let nextState = 0;
    if (automaton.nodes[currentState].children[ch]) {
      nextState = automaton.nodes[currentState].children[ch].id;
    }

    state = nextState;
    const matched = automaton.nodes[state].output;
    const matchedNodeIds = matched.length ? [state] : [];

    if (matched.length) {
      matches.push(...matched);
    }

    let explanation = `Start from state ${fromState} and read '${ch}'.`;
    if (fallbackStates.length) {
      explanation += ` Missing edge at ${fallbackStates.join(', ')} so the search follows failure links to state ${currentState}.`;
    }
    explanation += ` The next state becomes ${state}.`;

    steps.push({
      char: ch,
      fromState: fromState,
      transitionFrom: currentState,
      state: state,
      matched: matched,
      matchedNodeIds: matchedNodeIds,
      fallbackStates: fallbackStates,
      fallbackEdges: fallbackEdges,
      explanation: explanation,
    });
  }

  activeSearchSteps = steps;
  activeSearchStream = stream;
  playSearchAnimation(steps, stream);
  streamSummary.innerHTML = `
    <strong>Stream:</strong> ${stream}<br />
    <strong>Matches:</strong> ${matches.length ? Array.from(new Set(matches)).join(', ') : 'none'}
  `;
}

function addCharacterToStream() {
  const char = charInput.value.trim().toLowerCase();
  if (!char) {
    return;
  }

  const currentStream = (activeSearchStream || streamInput.value.trim().toLowerCase()).trim();
  const nextStream = currentStream + char;
  streamInput.value = nextStream;
  charInput.value = '';

  if (!automaton) {
    streamSummary.innerHTML = '<span class="muted">Build the automaton first.</span>';
    return;
  }

  const previousStep = activeSearchSteps[activeSearchSteps.length - 1];
  const fromState = previousStep ? previousStep.state : 0;
  const fallbackStates = [];
  const fallbackEdges = [];
  let currentState = fromState;

  while (currentState && !automaton.nodes[currentState].children[char]) {
    const nextState = automaton.nodes[currentState].fail;
    fallbackStates.push(currentState);
    fallbackEdges.push({ from: currentState, to: nextState });
    currentState = nextState;
  }

  let nextState = 0;
  if (automaton.nodes[currentState].children[char]) {
    nextState = automaton.nodes[currentState].children[char].id;
  }

  const matched = automaton.nodes[nextState].output;
  const matchedNodeIds = matched.length ? [nextState] : [];
  const step = {
    char,
    fromState,
    transitionFrom: currentState,
    state: nextState,
    matched,
    matchedNodeIds,
    fallbackStates,
    fallbackEdges,
    explanation: `Start from state ${fromState} and read '${char}'.`,
  };

  activeSearchSteps = [...activeSearchSteps, step];
  activeSearchStream = nextStream;
  renderSearchTrace(activeSearchSteps, activeSearchSteps.length - 1);
  renderStreamSteps(activeSearchSteps, activeSearchStream, Array.from(new Set(activeSearchSteps.flatMap((item) => item.matched))));
  renderSearchGraph(automaton, {
    phase: 'search',
    transitionFrom: step.transitionFrom,
    toState: step.state,
    fallbackStates: step.fallbackStates,
    fallbackEdges: step.fallbackEdges,
    matchedNodeIds: step.matchedNodeIds,
  });
  streamSummary.innerHTML = `
    <strong>Stream:</strong> ${activeSearchStream}<br />
    <strong>Matches:</strong> ${matched.length ? matched.join(', ') : 'none'}
  `;
}

function replayBuildToStep(steps, targetIndex) {
  const state = {
    root: createNode('', 0),
    nodes: [createNode('', 0)],
    queue: [],
  };
  state.nodes[0] = state.root;

  for (let index = 0; index <= targetIndex; index += 1) {
    applyBuildStep(steps[index], state);
  }

  automaton = { root: state.root, nodes: state.nodes };
  renderAutomaton(automaton, targetIndex >= 0 ? steps[targetIndex] : null);
  renderBuildTrace(steps, targetIndex);
  runStream();
}

function replaySearchToStep(steps, targetIndex) {
  if (!steps.length) {
    renderSearchTrace([], -1);
    renderStreamSteps([], '', []);
    return;
  }

  const visibleSteps = steps.slice(0, targetIndex + 1);
  const matches = Array.from(new Set(visibleSteps.flatMap((step) => step.matched)));
  const currentStep = visibleSteps[visibleSteps.length - 1];
  renderSearchTrace(steps, targetIndex);
  renderStreamSteps(visibleSteps, activeSearchStream, matches);
  renderSearchGraph(automaton, currentStep ? {
    phase: 'search',
    transitionFrom: currentStep.transitionFrom,
    toState: currentStep.state,
    fallbackStates: currentStep.fallbackStates,
    fallbackEdges: currentStep.fallbackEdges,
    matchedNodeIds: currentStep.matchedNodeIds,
  } : null);
}

function playSearchAnimation(steps, stream) {
  activeSearchSteps = steps;
  activeSearchStream = stream;
  clearTimeout(searchTimer);
  let stepIndex = 0;

  const advance = () => {
    if (stepIndex >= steps.length) {
      renderSearchTrace(steps, steps.length - 1);
      renderStreamSteps(steps, stream, Array.from(new Set(steps.flatMap((step) => step.matched))));
      return;
    }

    const currentStep = steps[stepIndex];
    const visibleSteps = steps.slice(0, stepIndex + 1);
    const matches = Array.from(new Set(visibleSteps.flatMap((step) => step.matched)));
    renderSearchTrace(steps, stepIndex);
    renderStreamSteps(visibleSteps, stream, matches);
    renderSearchGraph(automaton, {
      phase: 'search',
      transitionFrom: currentStep.transitionFrom,
      toState: currentStep.state,
      fallbackStates: currentStep.fallbackStates,
      fallbackEdges: currentStep.fallbackEdges,
      matchedNodeIds: currentStep.matchedNodeIds,
    });

    stepIndex += 1;
    searchTimer = window.setTimeout(advance, 700);
  };

  advance();
}

function jumpToSearchStep(targetIndex) {
  if (!activeSearchSteps.length) {
    return;
  }

  clearTimeout(searchTimer);
  replaySearchToStep(activeSearchSteps, targetIndex);
}

function playBuildAnimation(steps) {
  activeBuildSteps = steps;
  clearTimeout(buildTimer);
  const state = {
    root: createNode('', 0),
    nodes: [createNode('', 0)],
    queue: [],
  };
  state.nodes[0] = state.root;
  automaton = { root: state.root, nodes: state.nodes };
  renderAutomaton(automaton);
  renderSearchGraph(automaton);
  renderBuildTrace(steps, -1);

  let stepIndex = 0;

  const nextStep = () => {
    if (stepIndex >= steps.length) {
      automaton = { root: state.root, nodes: state.nodes };
      renderAutomaton(automaton);
      renderSearchGraph(automaton);
      renderBuildTrace(steps, steps.length - 1);
      buildBtn.disabled = false;
      runStream();
      return;
    }

    const step = steps[stepIndex];
    stepIndex += 1;
    applyBuildStep(step, state);
    automaton = { root: state.root, nodes: state.nodes };
    renderAutomaton(automaton, step);
    renderSearchGraph(automaton, step);
    renderBuildTrace(steps, stepIndex - 1);
    buildTimer = window.setTimeout(nextStep, 700);
  };

  buildBtn.disabled = true;
  nextStep();
}

function jumpToBuildStep(targetIndex) {
  if (!activeBuildSteps.length) {
    return;
  }

  clearTimeout(buildTimer);
  buildBtn.disabled = false;
  replayBuildToStep(activeBuildSteps, targetIndex);
}

function buildAutomatonFromSteps(steps) {
  const state = {
    root: createNode('', 0),
    nodes: [createNode('', 0)],
    queue: [],
  };
  state.nodes[0] = state.root;

  for (const step of steps) {
    applyBuildStep(step, state);
  }

  return { root: state.root, nodes: state.nodes };
}

function buildFromInput() {
  const patterns = normalizePatterns(patternInput.value);
  if (!patterns.length) {
    stats.innerHTML = '<span class="stat-chip">Enter at least one pattern.</span>';
    graph.innerHTML = '';
    buildTrace.innerHTML = '';
    searchTrace.innerHTML = '';
    streamSummary.innerHTML = '<span class="muted">No automaton to display yet.</span>';
    return;
  }

  clearTimeout(buildTimer);
  const steps = createBuildSteps(patterns);
  activeBuildSteps = steps;
  automaton = buildAutomatonFromSteps(steps);
  renderAutomaton(automaton);
  renderSearchGraph(automaton);
  playBuildAnimation(steps);
}

buildBtn.addEventListener('click', buildFromInput);
loadExampleBtn.addEventListener('click', () => {
  patternInput.value = 'he she hers his her';
  streamInput.value = 'ushers';
  buildFromInput();
});
runBtn.addEventListener('click', runStream);
stepBtn.addEventListener('click', addCharacterToStream);
charInput.addEventListener('keydown', (event) => {
  if (event.key === 'Enter') {
    event.preventDefault();
    addCharacterToStream();
  }
});

buildFromInput();
