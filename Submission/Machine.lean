import Frontier.CostModel

/-!
Multi-Root One-Parent Hollow Heap Dijkstra (Hansen–Kaplan–Tarjan–Zwick 2015, §2)
in the `Frontier.RAM` deep-embedded word RAM + comparison-addition model.

Formalization by Jerry Jiaheng Chen (@CubeJerry) with Google Antigravity.
Uses the `Frontier` computation model from `bigospeedrun/c-hd-proof`
(a fork of `spicylemonade/c-hd-proof`).
-/

namespace HollowSSSP

open Frontier Frontier.RAM

namespace Code

scoped infixl:65 " +ʷ " => WExpr.add
scoped infixl:65 " -ʷ " => WExpr.sub
scoped infixl:70 " *ʷ " => WExpr.mul
scoped infixl:70 " /ʷ " => WExpr.div
scoped infix:50  " <ʷ " => WExpr.lt
scoped infix:50  " =ʷ " => WExpr.eq

def wv (s : String) : WExpr := WExpr.var s
def wl (k : ℕ) : WExpr := WExpr.lit k
def wld (a : String) (i : WExpr) : WExpr := WExpr.load a i
def vv (s : String) : VExpr := VExpr.var s
def vld (a : String) (i : WExpr) : VExpr := VExpr.load a i

def seqList : List Stmt → Stmt
  | [] => Stmt.skip
  | [s] => s
  | s :: ss => Stmt.seq s (seqList ss)

/-- `rankedInsert(x)`: links full root `x` against occupied rank buckets `A[rank[x]]`,
    storing the resulting full root in `A[rank[x]]`. -/
def stmtRankedInsert : Stmt :=
  seqList [
    Stmt.wset "rx" (wld "rank" (wv "x")),
    Stmt.while (wld "A" (wv "rx") <ʷ wv "NONE") (seqList [
      Stmt.wset "y" (wld "A" (wv "rx")),
      Stmt.wstore "A" (wv "rx") (wv "NONE"),
      Stmt.vle "cmp" (vld "key" (wv "x")) (vld "key" (wv "y")),
      Stmt.ite (wv "cmp")
        (seqList [
          Stmt.wstore "next" (wv "y") (wld "child" (wv "x")),
          Stmt.wstore "child" (wv "x") (wv "y"),
          Stmt.wstore "isRoot" (wv "y") (wl 0),
          Stmt.wstore "rank" (wv "x") (wv "rx" +ʷ wl 1)
        ])
        (seqList [
          Stmt.wstore "next" (wv "x") (wld "child" (wv "y")),
          Stmt.wstore "child" (wv "y") (wv "x"),
          Stmt.wstore "isRoot" (wv "x") (wl 0),
          Stmt.wstore "rank" (wv "y") (wv "rx" +ʷ wl 1),
          Stmt.wset "x" (wv "y")
        ]),
      Stmt.wset "rx" (wld "rank" (wv "x"))
    ]),
    Stmt.wstore "A" (wv "rx") (wv "x")
  ]

/-- `insert(v_ins, k_ins)` in O(1) worst-case Frontier.RAM steps. -/
def stmtInsert : Stmt :=
  seqList [
    Stmt.wset "u_new" (wv "nextFree"),
    Stmt.wset "nextFree" (wv "nextFree" +ʷ wl 1),
    Stmt.wstore "item" (wv "u_new") (wv "v_ins"),
    Stmt.vstore "key" (wv "u_new") (vv "k_ins"),
    Stmt.wstore "rank" (wv "u_new") (wl 0),
    Stmt.wstore "child" (wv "u_new") (wv "NONE"),
    Stmt.wstore "next" (wv "u_new") (wv "NONE"),
    Stmt.wstore "isRoot" (wv "u_new") (wl 1),
    Stmt.wstore "pos" (wv "v_ins") (wv "u_new"),
    Stmt.wstore "roots" (wv "rootsLen") (wv "u_new"),
    Stmt.wset "rootsLen" (wv "rootsLen" +ʷ wl 1),
    Stmt.ite (wv "minIdx" =ʷ wv "NONE")
      (Stmt.wset "minIdx" (wv "u_new"))
      (seqList [
        Stmt.vle "cmp" (vv "k_ins") (vld "key" (wv "minIdx")),
        Stmt.ite (wv "cmp") (Stmt.wset "minIdx" (wv "u_new")) Stmt.skip
      ])
  ]

/-- `decreaseKey(v_dec, k_dec)` in O(1) worst-case Frontier.RAM steps.
    Uses `isRoot[u]` to update roots in-place without parent pointers. -/
def stmtDecreaseKey : Stmt :=
  seqList [
    Stmt.wset "u_old" (wld "pos" (wv "v_dec")),
    Stmt.ite (wld "isRoot" (wv "u_old"))
      (seqList [
        Stmt.vstore "key" (wv "u_old") (vv "k_dec"),
        Stmt.vle "cmp" (vv "k_dec") (vld "key" (wv "minIdx")),
        Stmt.ite (wv "cmp") (Stmt.wset "minIdx" (wv "u_old")) Stmt.skip
      ])
      (seqList [
        Stmt.wset "w_new" (wv "nextFree"),
        Stmt.wset "nextFree" (wv "nextFree" +ʷ wl 1),
        Stmt.wstore "item" (wv "w_new") (wv "v_dec"),
        Stmt.vstore "key" (wv "w_new") (vv "k_dec"),
        Stmt.wstore "next" (wv "w_new") (wv "NONE"),
        Stmt.wstore "isRoot" (wv "w_new") (wl 1),
        Stmt.wstore "item" (wv "u_old") (wv "NONE"),
        Stmt.wstore "pos" (wv "v_dec") (wv "w_new"),
        Stmt.wset "ru" (wld "rank" (wv "u_old")),
        Stmt.ite (wv "ru" <ʷ wl 3)
          (seqList [
            Stmt.wstore "rank" (wv "w_new") (wl 0),
            Stmt.wstore "child" (wv "w_new") (wv "NONE")
          ])
          (seqList [
            Stmt.wstore "rank" (wv "w_new") (wv "ru" -ʷ wl 2),
            Stmt.wset "c1" (wld "child" (wv "u_old")),
            Stmt.wset "c2" (wld "next" (wv "c1")),
            Stmt.wstore "child" (wv "w_new") (wld "next" (wv "c2")),
            Stmt.wstore "next" (wv "c2") (wv "NONE")
          ]),
        Stmt.wstore "roots" (wv "rootsLen") (wv "w_new"),
        Stmt.wset "rootsLen" (wv "rootsLen" +ʷ wl 1),
        Stmt.vle "cmp" (vv "k_dec") (vld "key" (wv "minIdx")),
        Stmt.ite (wv "cmp") (Stmt.wset "minIdx" (wv "w_new")) Stmt.skip
      ])
  ]

/-- Loop 1 of `deleteMin`: drain `roots[0..rootsLen-1]` into `L` (hollow) or `A` (full). -/
def stmtDrainRoots : Stmt :=
  seqList [
    Stmt.wset "idx" (wl 0),
    Stmt.while (wv "idx" <ʷ wv "rootsLen") (seqList [
      Stmt.wset "x" (wld "roots" (wv "idx")),
      Stmt.ite (wld "item" (wv "x") =ʷ wv "NONE")
        (seqList [
          Stmt.wstore "L" (wv "Llen") (wv "x"),
          Stmt.wset "Llen" (wv "Llen" +ʷ wl 1)
        ])
        stmtRankedInsert,
      Stmt.wset "idx" (wv "idx" +ʷ wl 1)
    ]),
    Stmt.wset "rootsLen" (wl 0)
  ]

/-- Inner child loop of `deleteMin` Loop 2: distribute children of hollow node `h_node`. -/
def stmtDestroyChildren : Stmt :=
  seqList [
    Stmt.wset "c_node" (wld "child" (wv "h_node")),
    Stmt.while (wv "c_node" <ʷ wv "NONE") (seqList [
      Stmt.wset "nxt" (wld "next" (wv "c_node")),
      Stmt.wstore "next" (wv "c_node") (wv "NONE"),
      Stmt.ite (wld "item" (wv "c_node") =ʷ wv "NONE")
        (seqList [
          Stmt.wstore "L" (wv "Llen") (wv "c_node"),
          Stmt.wset "Llen" (wv "Llen" +ʷ wl 1)
        ])
        (seqList [
          Stmt.wstore "isRoot" (wv "c_node") (wl 1),
          Stmt.wset "x" (wv "c_node"),
          stmtRankedInsert
        ]),
      Stmt.wset "c_node" (wv "nxt")
    ])
  ]

/-- Loop 2 of `deleteMin`: destroy all reachable hollow roots via stack `L`. -/
def stmtDestroyHollow : Stmt :=
  Stmt.while (wl 0 <ʷ wv "Llen") (seqList [
    Stmt.wset "Llen" (wv "Llen" -ʷ wl 1),
    Stmt.wset "h_node" (wld "L" (wv "Llen")),
    stmtDestroyChildren
  ])

/-- Loop 3 of `deleteMin`: rebuild `roots` and `minIdx` from rank buckets `A[0..maxRankCap-1]`. -/
def stmtRebuildRoots : Stmt :=
  seqList [
    Stmt.wset "minIdx" (wv "NONE"),
    Stmt.wset "idx" (wl 0),
    Stmt.while (wv "idx" <ʷ wv "maxRankCap") (seqList [
      Stmt.wset "cand" (wld "A" (wv "idx")),
      Stmt.ite (wv "cand" <ʷ wv "NONE")
        (seqList [
          Stmt.wstore "A" (wv "idx") (wv "NONE"),
          Stmt.wstore "roots" (wv "rootsLen") (wv "cand"),
          Stmt.wset "rootsLen" (wv "rootsLen" +ʷ wl 1),
          Stmt.ite (wv "minIdx" =ʷ wv "NONE")
            (Stmt.wset "minIdx" (wv "cand"))
            (seqList [
              Stmt.vle "cmp" (vld "key" (wv "cand")) (vld "key" (wv "minIdx")),
              Stmt.ite (wv "cmp") (Stmt.wset "minIdx" (wv "cand")) Stmt.skip
            ])
        ])
        Stmt.skip,
      Stmt.wset "idx" (wv "idx" +ʷ wl 1)
    ])
  ]

/-- `deleteMin()` storing extracted vertex in `u_min`. -/
def stmtDeleteMin : Stmt :=
  seqList [
    Stmt.wset "u_idx" (wv "minIdx"),
    Stmt.wset "u_min" (wld "item" (wv "u_idx")),
    Stmt.wstore "item" (wv "u_idx") (wv "NONE"),
    Stmt.wstore "pos" (wv "u_min") (wv "NONE"),
    Stmt.wset "Llen" (wl 0),
    stmtDrainRoots,
    stmtDestroyHollow,
    stmtRebuildRoots
  ]

/-- Build linked-list adjacency (`head[n]`, `enext[m]`, sentinel `m`). -/
def stmtBuildAdj : Stmt :=
  seqList [
    Stmt.walloc "head" (wv "n"),
    Stmt.walloc "enext" (wv "m"),
    Stmt.wset "i" (wl 0),
    Stmt.while (wv "i" <ʷ wv "n") (seqList [
      Stmt.wstore "head" (wv "i") (wv "m"),
      Stmt.wset "i" (wv "i" +ʷ wl 1)
    ]),
    Stmt.wset "e" (wl 0),
    Stmt.while (wv "e" <ʷ wv "m") (seqList [
      Stmt.wset "u_e" (wld "src" (wv "e")),
      Stmt.wstore "enext" (wv "e") (wld "head" (wv "u_e")),
      Stmt.wstore "head" (wv "u_e") (wv "e"),
      Stmt.wset "e" (wv "e" +ʷ wl 1)
    ])
  ]

/-- Allocate and initialize Dijkstra and Hollow Heap arrays, and insert source `s`. -/
def stmtSetup : Stmt :=
  seqList [
    stmtBuildAdj,
    Stmt.walloc "reach" (wv "n"),
    Stmt.walloc "settled" (wv "n"),
    Stmt.valloc "dist" (wv "n"),
    Stmt.wset "logNM" (wl 0),
    Stmt.wset "tmp" (wv "n" +ʷ wv "m" +ʷ wl 1),
    Stmt.while (wl 1 <ʷ wv "tmp") (seqList [
      Stmt.wset "tmp" (wv "tmp" /ʷ wl 2),
      Stmt.wset "logNM" (wv "logNM" +ʷ wl 1)
    ]),
    Stmt.wset "maxRankCap" (wl 2 *ʷ wv "logNM" +ʷ wl 4),
    Stmt.wset "nodeCap" (wv "n" +ʷ wv "m" +ʷ wl 1),
    Stmt.wset "NONE" (wv "nodeCap"),
    Stmt.walloc "item" (wv "nodeCap"),
    Stmt.valloc "key" (wv "nodeCap"),
    Stmt.walloc "rank" (wv "nodeCap"),
    Stmt.walloc "child" (wv "nodeCap"),
    Stmt.walloc "next" (wv "nodeCap"),
    Stmt.walloc "isRoot" (wv "nodeCap"),
    Stmt.walloc "pos" (wv "n"),
    Stmt.walloc "roots" (wv "nodeCap"),
    Stmt.walloc "L" (wv "nodeCap"),
    Stmt.walloc "A" (wv "maxRankCap"),
    Stmt.wset "i" (wl 0),
    Stmt.while (wv "i" <ʷ wv "n") (seqList [
      Stmt.wstore "pos" (wv "i") (wv "NONE"),
      Stmt.wset "i" (wv "i" +ʷ wl 1)
    ]),
    Stmt.wset "i" (wl 0),
    Stmt.while (wv "i" <ʷ wv "maxRankCap") (seqList [
      Stmt.wstore "A" (wv "i") (wv "NONE"),
      Stmt.wset "i" (wv "i" +ʷ wl 1)
    ]),
    Stmt.wset "nextFree" (wl 0),
    Stmt.wset "rootsLen" (wl 0),
    Stmt.wset "minIdx" (wv "NONE"),
    Stmt.wstore "reach" (wv "s") (wl 1),
    Stmt.vstore "dist" (wv "s") VExpr.zero,
    Stmt.wset "v_ins" (wv "s"),
    Stmt.vset "k_ins" VExpr.zero,
    stmtInsert
  ]

/-- Relax a single outgoing edge `e` from settled vertex `u_min` with distance `du`. -/
def stmtRelaxEdge : Stmt :=
  seqList [
    Stmt.wset "v_dst" (wld "dst" (wv "e")),
    Stmt.ite (wld "settled" (wv "v_dst"))
      Stmt.skip
      (seqList [
        Stmt.vset "cand_d" (VExpr.add (vv "du") (vld "w" (wv "e"))),
        Stmt.ite (wld "reach" (wv "v_dst"))
          (seqList [
            Stmt.vle "le_old" (vld "dist" (wv "v_dst")) (vv "cand_d"),
            Stmt.ite (wv "le_old")
              Stmt.skip
              (seqList [
                Stmt.vstore "dist" (wv "v_dst") (vv "cand_d"),
                Stmt.wset "v_dec" (wv "v_dst"),
                Stmt.vset "k_dec" (vv "cand_d"),
                stmtDecreaseKey
              ])
          ])
          (seqList [
            Stmt.wstore "reach" (wv "v_dst") (wl 1),
            Stmt.vstore "dist" (wv "v_dst") (vv "cand_d"),
            Stmt.wset "v_ins" (wv "v_dst"),
            Stmt.vset "k_ins" (vv "cand_d"),
            stmtInsert
          ])
      ]),
    Stmt.wset "e" (wld "enext" (wv "e"))
  ]

/-- Single iteration of Dijkstra's main loop. -/
def stmtDijkstraStep : Stmt :=
  seqList [
    stmtDeleteMin,
    Stmt.wstore "settled" (wv "u_min") (wl 1),
    Stmt.vset "du" (vld "dist" (wv "u_min")),
    Stmt.wset "e" (wld "head" (wv "u_min")),
    Stmt.while (wv "e" <ʷ wv "m") stmtRelaxEdge
  ]

/-- Full Multi-Root One-Parent Hollow Heap Dijkstra program body. -/
def hollowDijkstraBody : Stmt :=
  Stmt.seq stmtSetup (Stmt.while (wv "minIdx" <ʷ wv "NONE") stmtDijkstraStep)

end Code

/-- `wordExp := 2` ensures `cap = (n + m + 2)^3` exceeds every word value for all `n ≥ 1, m ≥ 0`. -/
def hollowDijkstraProgram : Program where
  wordExp := 2
  procs   := []
  body    := Code.hollowDijkstraBody

end HollowSSSP
