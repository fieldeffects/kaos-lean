// Generated from fieldeffects/kaos src/chaos.c — attractor registry for docs/index.html
const ATTRACTORS = [
  {
    id: 'tsucs2',
    label: 'TSUCS2 — Three-Scroll Unified Chaotic System',
    state: [1, 1, 1],
    horizon: 30000, transient: 5000, heatSteps: 10000,
    params: {
      a: { lo: 0, hi: 100, step: 0.5, def: 40 },
      b: { lo: 0, hi: 2, step: 0.01, def: 0.16 },
      c: { lo: -60, hi: 100, step: 0.8, def: 55 },
      d: { lo: -40, hi: 60, step: 0.5, def: 20 },
      e: { lo: -10, hi: 10, step: 0.1, def: 1.833 },
      f: { lo: 0, hi: 2, step: 0.01, def: 0.65 },
      t: { lo: 1e-4, hi: 1e-2, step: null, def: 0.001, log: true }
    },
    variants: {
      standard: { label: 'standard (c*x)',
        step: (p, sx, sy, sz) => { const nx = sx + p.t*(p.a*(sy-sx) + p.b*sx*sz); const ny = sy + p.t*(p.c*nx - nx*sz + p.d*sy); const nz = sz + p.t*(p.e*sz + nx*ny - p.f*nx*nx); return [nx, ny, nz]; } },
      literal:  { label: 'literal Kaos (c*y)',
        step: (p, sx, sy, sz) => { const nx = sx + p.t*(p.a*(sy-sx) + p.b*sx*sz); const ny = sy + p.t*(p.c*sy - nx*sz + p.d*sy); const nz = sz + p.t*(p.e*sz + nx*ny - p.f*nx*nx); return [nx, ny, nz]; } }
    },
    defaultVariant: 'standard',
    cert: { a: [32.5, 100, null, null], b: [0.01, 1.27, null, null], c: [-60, 86.4, -60, 4],
            d: [-40, 25, -40, -30.5], e: [-10, 6.8, null, null], f: [0.52, 0.73, null, null], t: [1e-4, 0.009, null, null] },
    sweeps: true
  },
  {
    id: 'lorenz',
    label: 'Lorenz',
    state: [0.1, 0, 0],
    horizon: 30000, transient: 5000, heatSteps: 10000,
    params: {
      a: { lo: 1, hi: 30, step: 0.1, def: 10 },
      b: { lo: 1, hi: 60, step: 0.1, def: 28 },
      c: { lo: 0.5, hi: 5, step: 0.01, def: 8/3 },
      t: { lo: 1e-4, hi: 5e-2, step: null, def: 0.01, log: true },
      delta: { lo: 0.1, hi: 2, step: 0.01, def: 1 }
    },
    variants: {
      standard: { label: 'lorenz',
        step: (p, sx, sy, sz) => { const nx = sx + p.t*p.a*(sy-sx)*p.delta; const ny = sy + p.t*(nx*(p.b-sz)-sy)*p.delta; const nz = sz + p.t*(nx*ny - p.c*sz)*p.delta; return [nx, ny, nz]; } }
    },
    defaultVariant: 'standard',
    cert: { a: [1, 30, null, null], b: [1, 60, null, null], c: [0.5, 5, null, null],
            delta: [0.1, 2, null, null], t: [1e-4, 0.05, null, null] },
    sweeps: false
  },
  {
    id: 'roessler',
    label: 'Rössler',
    state: [1, 1, 1],
    horizon: 30000, transient: 5000, heatSteps: 8000,
    params: {
      a: { lo: 0, hi: 2, step: 0.01, def: 0.2 },
      b: { lo: 0, hi: 2, step: 0.01, def: 0.2 },
      c: { lo: 0, hi: 15, step: 0.075, def: 5.7 },
      t: { lo: 0.0001, hi: 0.1, step: null, def: 0.01, log: true }
    },
    variants: {
      standard: { label: 'Rössler', step: (p,sx,sy,sz)=>{ const nx = sx+p.t*(-sy-sz); const ny = sy+p.t*(nx+p.a*sy); const nz = sz+p.t*(p.b+sz*(nx-p.c)); return [nx,ny,nz]; } }
    },
    defaultVariant: 'standard',
    cert: {"a": [0.0, 0.35, null, null], "b": [0.0, 2.0, null, null], "c": [0.75, 15.0, null, null], "t": [0.0001, 0.08413951416451948, null, null]},
    sweeps: false
  },
  {
    id: 'hopf',
    label: 'Hopf',
    state: [0.01, 0.01],
    horizon: 30000, transient: 5000, heatSteps: 8000,
    params: {
      p: { lo: -1, hi: 2, step: 0.015, def: 0.11 },
      t: { lo: 0.0001, hi: 0.1, step: null, def: 0.01, log: true }
    },
    variants: {
      standard: { label: 'Hopf', step: (p,sx,sy)=>{ const nx = sx+p.t*(-sy+sx*(p.p-(sx*sx+sy*sy))); const ny = sy+p.t*(nx+sy*(p.p-(nx*nx+sy*sy))); return [nx,ny]; } }
    },
    defaultVariant: 'standard',
    cert: {"p": [-1.0, 2.0, null, null], "t": [0.0001, 0.1, null, null]},
    sweeps: false
  },
  {
    id: 'helmholz',
    label: 'Helmholz',
    state: [0.1, 0.1, 0.1],
    horizon: 30000, transient: 5000, heatSteps: 8000,
    params: {
      theta: { lo: 0, hi: 10, step: 0.05, def: 5.11 },
      delta: { lo: 0, hi: 2, step: 0.01, def: 0.55 },
      t: { lo: 0.0001, hi: 0.1, step: null, def: 0.01, log: true }
    },
    variants: {
      standard: { label: 'Helmholz', step: (p,sx,sy,sz)=>{ const nx = sx+p.t*sy; const ny = sy+p.t*p.theta*sz; const nz = sz+p.t*(-sz-p.delta*ny-nx-nx*nx); return [nx,ny,nz]; } }
    },
    defaultVariant: 'standard',
    cert: {"theta": [0.0, 10.0, null, null], "delta": [0.55, 2.0, null, null], "t": [0.0001, 0.01778279410038923, null, null]},
    sweeps: false
  },
  {
    id: 'sprott',
    label: 'Sprott',
    state: [0.1, 0.1, 0.1],
    horizon: 30000, transient: 5000, heatSteps: 8000,
    params: {
      t: { lo: 0.001, hi: 1, step: null, def: 0.1, log: true }
    },
    variants: {
      standard: { label: 'Sprott', step: (p,sx,sy,sz)=>{ const nx = sx+p.t*sy; const ny = sy+p.t*(sy*sz-nx); const nz = sz+p.t*(1-ny*ny); return [nx,ny,nz]; } }
    },
    defaultVariant: 'standard',
    cert: {"t": [0.001, 0.1778279410038923, null, null]},
    sweeps: false
  },
  {
    id: 'sprottlinz',
    label: 'Sprott-Linz',
    state: [0.1, 0.1, 0.1],
    horizon: 30000, transient: 5000, heatSteps: 8000,
    params: {
      a: { lo: 0, hi: 3, step: 0.015, def: 0.5 },
      t: { lo: 0.001, hi: 1, step: null, def: 0.1, log: true }
    },
    variants: {
      standard: { label: 'Sprott-Linz', step: (p,sx,sy,sz)=>{ const nx = sx+p.t*(sy+sz); const ny = sy+p.t*(sy*p.a-nx); const nz = sz+p.t*(nx*nx-sz); return [nx,ny,nz]; } }
    },
    defaultVariant: 'standard',
    cert: {"a": [0.0, 0.375, null, null], "t": [0.001, 0.018836490894898, null, null]},
    sweeps: false
  },
  {
    id: 'sprottlinzd',
    label: 'Sprott-Linz D',
    state: [0.1, 0.1, 0.1],
    horizon: 30000, transient: 5000, heatSteps: 8000,
    params: {
      a: { lo: 0, hi: 6, step: 0.03, def: 3 },
      t: { lo: 0.0001, hi: 0.1, step: null, def: 0.01, log: true }
    },
    variants: {
      standard: { label: 'Sprott-Linz D', step: (p,sx,sy,sz)=>{ const nx = sx-p.t*sy; const ny = sy+p.t*(nx+sz); const nz = sz+p.t*(nx*sz+p.a*ny*ny); return [nx,ny,nz]; } }
    },
    defaultVariant: 'standard',
    cert: {"a": [0.0, 3.9000000000000004, null, null], "t": [0.0001, 0.01778279410038923, null, null]},
    sweeps: false
  },
  {
    id: 'sprott6',
    label: 'Sprott 6-term',
    state: [0.1, 0.1, 0.1],
    horizon: 30000, transient: 5000, heatSteps: 8000,
    params: {
      a: { lo: 0, hi: 2, step: 0.01, def: 0.8 },
      b: { lo: 0, hi: 2, step: 0.01, def: 0.5 },
      c: { lo: 0, hi: 1, step: 0.005, def: 0.1 },
      d: { lo: 0, hi: 3, step: 0.015, def: 1 },
      t: { lo: 0.0001, hi: 0.1, step: null, def: 0.01, log: true }
    },
    variants: {
      standard: { label: 'Sprott 6-term', step: (p,sx,sy,sz)=>{ const nx = sx+p.t*sy*p.a; const ny = sy-p.t*(sy*sz+nx); const nz = sz+p.t*(p.b*ny*ny-p.c*nx-p.d); return [nx,ny,nz]; } }
    },
    defaultVariant: 'standard',
    cert: {"a": [0.0, 2.0, null, null], "b": [0.05, 2.0, null, null], "c": [0.0, 1.0, null, null], "d": [0.0, 3.0, null, null], "t": [0.0001, 0.1, null, null]},
    sweeps: false
  },
  {
    id: 'rayleighbenard',
    label: 'Rayleigh-Bénard',
    state: [0.01, 0, 0],
    horizon: 30000, transient: 5000, heatSteps: 8000,
    params: {
      a: { lo: 0, hi: 20, step: 0.1, def: 9 },
      r: { lo: 0, hi: 30, step: 0.15, def: 12 },
      b: { lo: 0, hi: 10, step: 0.05, def: 5 },
      t: { lo: 0.001, hi: 1, step: null, def: 0.19, log: true }
    },
    variants: {
      standard: { label: 'Rayleigh-Bénard', step: (p,sx,sy,sz)=>{ const nx = p.t*(-p.a*sx+p.a*sy); const ny = p.t*(p.r*nx-sy-nx*sz); const nz = p.t*(nx*ny-p.b*sz); return [nx,ny,nz]; } }
    },
    defaultVariant: 'standard',
    cert: {"a": [0.0, 1.0, null, null], "r": [null, null, null, null], "b": [null, null, null, null], "t": [0.001, 0.05308844442309882, null, null]},
    sweeps: false
  },
  {
    id: 'wang',
    label: 'Wang',
    state: [0.1, 0.1, 0.1, 0],
    horizon: 30000, transient: 5000, heatSteps: 8000,
    params: {
      a: { lo: 0, hi: 40, step: 0.2, def: 27.5 },
      b: { lo: 0, hi: 10, step: 0.05, def: 3 },
      c: { lo: 0, hi: 30, step: 0.15, def: 19.3 },
      d: { lo: 0, hi: 6, step: 0.03, def: 3.3 },
      h: { lo: 0, hi: 6, step: 0.03, def: 2.9 },
      t: { lo: 0.0001, hi: 0.01, step: null, def: 0.001, log: true }
    },
    variants: {
      standard: { label: 'Wang', step: (p,sx,sy,sz,sw)=>{ const nx = sx+p.t*p.a*(sy-sx); const ny = sy+p.t*(p.b*nx+p.c*sy-nx*sz+sw); const nz = sz+p.t*(ny*ny-p.h*sz); const nw = -p.d*ny; return [nx,ny,nz,nw]; } }
    },
    defaultVariant: 'standard',
    cert: {"a": [17.0, 40.0, null, null], "b": [0.0, 10.0, null, null], "c": [0.0, 27.0, null, null], "d": [0.0, 6.0, null, null], "h": [0.0, 6.0, null, null], "t": [0.0001, 0.008912509381337459, null, null]},
    sweeps: false
  },
  {
    id: 'yuwang',
    label: 'Yu-Wang',
    state: [0.1, 0.1, 0.1],
    horizon: 30000, transient: 5000, heatSteps: 8000,
    params: {
      a: { lo: 0, hi: 20, step: 0.1, def: 10 },
      b: { lo: 0, hi: 60, step: 0.3, def: 40 },
      c: { lo: 0, hi: 5, step: 0.025, def: 2 },
      d: { lo: 0, hi: 5, step: 0.025, def: 2.5 },
      t: { lo: 0.0001, hi: 0.01, step: null, def: 0.001, log: true }
    },
    variants: {
      standard: { label: 'Yu-Wang', step: (p,sx,sy,sz)=>{ const nx = sx+p.t*p.a*(sy-sx); const ny = sy+p.t*(p.b*nx-p.c*nx*sz); const nz = sz+p.t*(Math.exp(nx*ny)-p.d*sz); return [nx,ny,nz]; } }
    },
    defaultVariant: 'standard',
    cert: {"a": [0.0, 20.0, null, null], "b": [0.0, 60.0, null, null], "c": [0.125, 5.0, null, null], "d": [0.0, 5.0, null, null], "t": [0.0001, 0.0035481338923357532, null, null]},
    sweeps: false
  },
  {
    id: 'tsucs',
    label: 'TSUCS (literal)',
    state: [1, 1, 1],
    horizon: 30000, transient: 5000, heatSteps: 8000,
    params: {
      a: { lo: 0, hi: 80, step: 0.4, def: 40 },
      b: { lo: 0, hi: 2, step: 0.01, def: 0.5 },
      c: { lo: 0, hi: 40, step: 0.2, def: 20 },
      d: { lo: 0, hi: 3, step: 0.015, def: 0.833 },
      e: { lo: 0, hi: 2, step: 0.01, def: 0.65 },
      t: { lo: 0.0001, hi: 0.01, step: null, def: 0.001, log: true }
    },
    variants: {
      standard: { label: 'TSUCS (literal)', step: (p,sx,sy,sz)=>{ const nx = sx+p.t*(p.a*(sy-sx)+p.b*sx*sz); const ny = sy+p.t*(p.c*sy-nx*sz); const nz = sz+p.t*(p.d*sz+nx*ny-p.e*nx*nx); return [nx,ny,nz]; } }
    },
    defaultVariant: 'standard',
    cert: {"a": [34.0, 62.0, null, null], "b": [0.4, 1.05, null, null], "c": [7.0, 24.0, null, null], "d": [0.0, 1.7999999999999998, null, null], "e": [0.6, 0.8, null, null], "t": [0.0001, 0.001584893192461114, null, null]},
    sweeps: false
  },
  {
    id: 'aizawa',
    label: 'Aizawa',
    state: [0.1, 0, 0],
    horizon: 30000, transient: 5000, heatSteps: 8000,
    params: {
      a: { lo: 0, hi: 3, step: 0.015, def: 0.95 },
      b: { lo: 0, hi: 2, step: 0.01, def: 0.7 },
      c: { lo: 0, hi: 2, step: 0.01, def: 0.6 },
      d: { lo: 0, hi: 6, step: 0.03, def: 3.5 },
      e: { lo: 0, hi: 1, step: 0.005, def: 0.25 },
      f: { lo: 0, hi: 1, step: 0.005, def: 0.1 },
      t: { lo: 0.0001, hi: 0.1, step: null, def: 0.01, log: true }
    },
    variants: {
      standard: { label: 'Aizawa', step: (p,sx,sy,sz)=>{ const nx = sx+p.t*((sz-p.b)*sx-p.d*sy); const ny = sy+p.t*((sz-p.b)*sy+p.d*nx); const nz = sz+p.t*(p.c+p.a*sz-sz*sz*sz/3-(nx*nx+ny*ny)*(1+p.e*sz)+p.f*sz*nx*nx*nx); return [nx,ny,nz]; } }
    },
    defaultVariant: 'standard',
    cert: {"a": [0.0, 3.0, null, null], "b": [0.0, 2.0, null, null], "c": [0.0, 2.0, null, null], "d": [0.0, 6.0, null, null], "e": [0.0, 1.0, null, null], "f": [0.0, 1.0, null, null], "t": [0.0001, 0.1, null, null]},
    sweeps: false
  },
  {
    id: 'halvorsen',
    label: 'Halvorsen',
    state: [0.1, 0, 0],
    horizon: 30000, transient: 5000, heatSteps: 8000,
    params: {
      a: { lo: 0, hi: 4, step: 0.02, def: 1.4 },
      t: { lo: 0.0001, hi: 0.1, step: null, def: 0.01, log: true }
    },
    variants: {
      standard: { label: 'Halvorsen', step: (p,sx,sy,sz)=>{ const nx = sx+p.t*(-p.a*sx-4*sy-4*sz-sy*sy); const ny = sy+p.t*(-p.a*sy-4*sz-4*nx-sz*sz); const nz = sz+p.t*(-p.a*sz-4*nx-4*ny-nx*nx); return [nx,ny,nz]; } }
    },
    defaultVariant: 'standard',
    cert: {"a": [1.6, 4.0, null, null], "t": [0.0001, 0.004466835921509635, null, null]},
    sweeps: false
  },
  {
    id: 'ikeda',
    label: 'Ikeda (map)',
    state: [0.8, 0.7],
    horizon: 30000, transient: 5000, heatSteps: 8000,
    params: {
      u: { lo: 0, hi: 1.5, step: 0.0075, def: 0.918 }
    },
    variants: {
      standard: { label: 'Ikeda (map)', step: (p,sx,sy)=>{const t=0.4-6/(1+sx*sx+sy*sy); const nx=1+p.u*(sx*Math.cos(t)-sy*Math.sin(t)); const ny=p.u*(nx*Math.sin(t)+sy*Math.cos(t)); return [nx,ny];} }
    },
    defaultVariant: 'standard',
    cert: {"u": [0.0, 0.9750000000000001, null, null]},
    sweeps: false
  },
  {
    id: 'duffing',
    label: 'Duffing (map)',
    state: [0.1, 0.1],
    horizon: 30000, transient: 5000, heatSteps: 8000,
    params: {
      a: { lo: 0, hi: 4, step: 0.02, def: 2.75 },
      b: { lo: 0, hi: 1, step: 0.005, def: 0.2 }
    },
    variants: {
      standard: { label: 'Duffing (map)', step: (p,sx,sy)=>[sy, (p.a-p.b)*sy-sy*sy*sy] }
    },
    defaultVariant: 'standard',
    cert: {"a": [0.0, 3.2, null, null], "b": [0.0, 1.0, null, null]},
    sweeps: false
  },
  {
    id: 'henon',
    label: 'Hénon (map)',
    state: [0, 0],
    horizon: 30000, transient: 5000, heatSteps: 8000,
    params: {
      a: { lo: 0, hi: 2, step: 0.01, def: 1.4 },
      b: { lo: 0, hi: 1, step: 0.005, def: 0.3 },
      t: { lo: 0.5, hi: 1.5, step: 0.005, def: 1 }
    },
    variants: {
      standard: { label: 'Hénon (map)', step: (p,sx,sy)=>[p.t*(1-p.a*sx*sx+sy), p.t*p.b*sx] }
    },
    defaultVariant: 'standard',
    cert: {"a": [0.0, 1.4, null, null], "b": [0.0, 0.3, null, null], "t": [0.5, 1.0, null, null]},
    sweeps: false
  },
  {
    id: 'gingerbreadman',
    label: 'Gingerbreadman (map)',
    state: [0, 0],
    horizon: 30000, transient: 5000, heatSteps: 8000,
    params: {
      t: { lo: 0.0001, hi: 0.1, step: null, def: 0.001, log: true }
    },
    variants: {
      standard: { label: 'Gingerbreadman (map)', step: (p,sx,sy)=>{ const nx = sx+p.t*(1-sy+Math.abs(sx)); const ny = sy+p.t*nx; return [nx,ny]; } }
    },
    defaultVariant: 'standard',
    cert: {"t": [0.0001, 0.1, null, null]},
    sweeps: false
  },
  {
    id: 'vanderpol',
    label: 'Van der Pol',
    state: [0.1, 0.1],
    horizon: 30000, transient: 5000, heatSteps: 8000,
    params: {
      f: { lo: 0, hi: 3, step: 0.015, def: 1.2 },
      m: { lo: 0, hi: 3, step: 0.015, def: 1 },
      t: { lo: 0.001, hi: 1, step: null, def: 0.1, log: true }
    },
    variants: {
      standard: { label: 'Van der Pol', step: (p,sx,sy)=>{ const nx = sx+p.t*sy; const ny = sy+p.t*(p.m*(p.f-nx*nx)*sy-nx); return [nx,ny]; } }
    },
    defaultVariant: 'standard',
    cert: {"f": [0.0, 3.0, null, null], "m": [0.0, 3.0, null, null], "t": [0.001, 0.25118864315095824, null, null]},
    sweeps: false
  },
  {
    id: 'kaplanyorke',
    label: 'Kaplan-Yorke (map)',
    state: [0, 0, 4294967295],
    horizon: 30000, transient: 5000, heatSteps: 8000,
    params: {
      t: { lo: 0.001, hi: 1, step: null, def: 0.1, log: true },
      alpha: { lo: -1, hi: 1, step: 0.01, def: 0 }
    },
    variants: {
      standard: { label: 'Kaplan-Yorke (map)', step: (p,sx,sy,sa)=>{const f=(2*sa)%2147483647; const nx=sx+p.t*(sa/2147483647); const ny=sy+p.t*(p.alpha*sy+Math.cos(4*Math.PI*nx)); return [nx,ny,f];} }
    },
    defaultVariant: 'standard',
    cert: {"t": [0.001, 1.0, null, null], "alpha": [-1.0, 0.10000000000000009, null, null]},
    sweeps: false
  },
  {
    id: 'rabinovichfabrikant',
    label: 'Rabinovich-Fabrikant',
    state: [0.1, 0.1, 0.1],
    horizon: 30000, transient: 5000, heatSteps: 8000,
    params: {
      theta: { lo: 0, hi: 2, step: 0.01, def: 0.87 },
      alpha: { lo: 0, hi: 3, step: 0.015, def: 1.1 },
      t: { lo: 0.0001, hi: 0.1, step: null, def: 0.01, log: true }
    },
    variants: {
      standard: { label: 'Rabinovich-Fabrikant', step: (p,sx,sy,sz)=>{ const nx = sx+p.t*(sy*(sx-1+sx*sx)+p.theta*sx); const ny = sy+p.t*(nx*(3*sz+1-nx*nx)+p.theta*sy); const nz = sz-2*p.t*sz*(p.alpha+nx*ny); return [nx,ny,nz]; } }
    },
    defaultVariant: 'standard',
    cert: {"theta": [0.0, 0.4, null, null], "alpha": [null, null, null, null], "t": [0.0001, 0.0007943282347242813, null, null]},
    sweeps: false
  },
  {
    id: 'chenlee',
    label: 'Chen-Lee',
    state: [1, 1, 1],
    horizon: 30000, transient: 5000, heatSteps: 8000,
    params: {
      a: { lo: 0, hi: 60, step: 0.3, def: 45 },
      b: { lo: 0, hi: 10, step: 0.05, def: 3 },
      c: { lo: 0, hi: 40, step: 0.2, def: 28 },
      t: { lo: 0.0001, hi: 0.01, step: null, def: 0.0035, log: true }
    },
    variants: {
      standard: { label: 'Chen-Lee', step: (p,sx,sy,sz)=>{ const nx = sx+p.t*p.a*(sy-sx); const ny = sy+p.t*((p.c-p.a)*nx-nx*sz+p.c*sy); const nz = sz+p.t*(nx*ny-p.b*sz); return [nx,ny,nz]; } }
    },
    defaultVariant: 'standard',
    cert: {"a": [37.5, 60.0, null, null], "b": [0.0, 10.0, null, null], "c": [0.0, 33.0, null, null], "t": [0.0001, 0.01, null, null]},
    sweeps: false
  },
  {
    id: 'chua',
    label: 'Chua',
    state: [1, 1, 1],
    horizon: 30000, transient: 5000, heatSteps: 8000,
    params: {
      alpha: { lo: 0, hi: 25, step: 0.125, def: 15.6 },
      beta: { lo: 0, hi: 40, step: 0.2, def: 28 },
      ma: { lo: -2, hi: 0, step: 0.01, def: -1.143 },
      mb: { lo: -2, hi: 0, step: 0.01, def: -0.714 },
      t: { lo: 0.001, hi: 1, step: null, def: 0.1, log: true }
    },
    variants: {
      standard: { label: 'Chua', step: (p,sx,sy,sz)=>{const h=p.ma*sx+0.5*(p.ma-p.mb)*(Math.abs(sx+1)-Math.abs(sx-1));return [p.t*(p.alpha*(sy-sx-h)), p.t*(sx-sy+sz), -p.t*p.beta*sy];} }
    },
    defaultVariant: 'standard',
    cert: {"alpha": [0.0, 25.0, null, null], "beta": [0.0, 40.0, null, null], "ma": [-1.55, -0.44999999999999996, null, null], "mb": [-2.0, 0.0, null, null], "t": [0.001, 0.21134890398366477, null, null]},
    sweeps: false
  },
];
