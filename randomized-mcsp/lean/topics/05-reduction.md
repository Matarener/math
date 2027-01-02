# 05 · Finite reduction and failure examples

[Catalogue](README.md) · [Guide](../README.md) · [Start in Final](../MCSPAudit/Final.lean)

6 modules · 46 theorems · Draft 6-7

Combine accounting inequalities and check examples that expose missing assumptions.

The types below are pretty-printed from the imported Lean environment. Open a source line for local notation, definitions and the proof.

[Bounds](#bounds) · [Columns](#columns) · [Early](#early) · [Final](#final) · [Pitfalls](#pitfalls) · [Price](#price)

## Bounds

[Module](../MCSPAudit/Bounds.lean) · 4 named theorems

### 0433 · [Audit.aggregate](../MCSPAudit/Bounds.lean#L10)

```lean
∀ (Ω : List Audit.Bits) (f : Audit.Bits → Audit.Forest) (gs : List Audit.Guards.Gate)
  (N a S p b : Nat),
  (∀ (x : Audit.Bits),
      x ∈ Ω →
        2 * N + a ≤
          S + 2 * (p + b) + 3 * (f x).comparisons + 22 * (f x).marks +
            2 * Audit.Guards.charges gs x) →
    2 * (Ω.length * N) + Ω.length * a ≤
      ((Ω.length * S + 2 * (Ω.length * p + Ω.length * b) +
            3 * Audit.total Ω fun x => (f x).comparisons) +
          22 * Audit.total Ω fun x => (f x).marks) +
        2 * Audit.total Ω (Audit.Guards.charges gs)
```

### 0434 · [Audit.sum_bound](../MCSPAudit/Bounds.lean#L34)

```lean
∀ (Ω : List Audit.Bits) (f u : Audit.Bits → Nat) (c k : Nat),
  (∀ (x : Audit.Bits), x ∈ Ω → f x ≤ c + k * u x) →
    Audit.total Ω f ≤ Ω.length * c + k * Audit.total Ω u
```

### 0435 · [Audit.sectionSix](../MCSPAudit/Bounds.lean#L48)

```lean
∀ (Ω A : List Audit.Bits) (ids : List Nat) (acc : Audit.Bits → Prop) (R : Audit.Reducer)
  (f : Audit.Bits → Audit.Forest) (gs : List Audit.Guards.Gate) (u : Audit.Bits → Nat)
  (N a S p b H J original τ : Nat),
  Audit.Guards.Uniform Ω →
    Ω ⊆ A →
      Audit.Local A ids acc →
        A.length ≤ 2 ^ b →
          ids.Nodup →
            N ≤ ids.length + p →
              (∀ (x : Audit.Bits),
                  x ∈ Ω →
                    ∀ (y : Audit.Bits),
                      (∀ (part : Audit.Part), part ∈ f x → Audit.Part.holds x y part) →
                        acc y) →
                (∀ (x : Audit.Bits), x ∈ Ω → (f x).cost + a ≤ S) →
                  gs.length ≤ a →
                    (∀ (g : Audit.Guards.Gate), g ∈ gs → Audit.Guards.Eligible Ω g) →
                      (∀ (x : Audit.Bits),
                          x ∈ Ω → (f x).extra R x ≤ Audit.Guards.charges gs x) →
                        Audit.RepairData Ω f u H J original →
                          Ω.length * J ≤ 2 * (Ω.length * τ) + 16 * Audit.total Ω u →
                            7 * (Ω.length * a) + 16 * (Ω.length * N) ≤
                              8 *
                                (Ω.length * S + 2 * (Ω.length * p + Ω.length * b) +
                                        3 * Ω.length +
                                      25 * (Ω.length * H) +
                                    44 * (Ω.length * τ) +
                                  423 * Audit.total Ω u)
```

### 0436 · [Audit.published](../MCSPAudit/Bounds.lean#L78)

```lean
∀ (a N S pb unit H τ U : Nat),
  7 * a + 16 * N ≤ 8 * (S + 2 * pb + 3 * unit + 25 * H + 44 * τ + 423 * U) →
    13 * a + 32 * N ≤ 16 * (S + 2 * pb + 3 * unit + 42 * H + 78 * τ + 729 * U)
```

## Columns

[Module](../MCSPAudit/Columns.lean) · 14 named theorems

### 0437 · [Audit.Col.flip_parity](../MCSPAudit/Columns.lean#L12)

```lean
∀ (x : Audit.Bits) (i : Nat) (r : Audit.Row),
  Audit.parity (Audit.Col.flip x i) r = (Audit.parity x r ^^ Audit.Col.coeff i r)
```

### 0438 · [Audit.Col.coeff_mem](../MCSPAudit/Columns.lean#L21)

```lean
∀ {i : Nat} {r : Audit.Row}, Audit.Col.coeff i r = true → i ∈ r
```

### 0439 · [Audit.Col.single](../MCSPAudit/Columns.lean#L29)

```lean
∀ {rs : Audit.Rows} {i : Nat} (x : Audit.Bits),
  Audit.Col.column rs i = [] → Audit.Agree x (Audit.Col.flip x i) rs
```

### 0440 · [Audit.Col.double](../MCSPAudit/Columns.lean#L35)

```lean
∀ {rs : Audit.Rows} {i j : Nat} (x : Audit.Bits),
  Audit.Col.column rs i = Audit.Col.column rs j →
    Audit.Agree x (Audit.Col.flip (Audit.Col.flip x i) j) rs
```

### 0441 · [Audit.Col.restrictIds](../MCSPAudit/Columns.lean#L51)

```lean
∀ {rs : Audit.Rows} {xs ys : List Nat} {d : List Audit.Bits},
  Audit.Col.Closed rs xs d → ys ⊆ xs → Audit.Col.Closed rs ys d
```

### 0442 · [Audit.Col.restrictBit](../MCSPAudit/Columns.lean#L55)

```lean
∀ {rs : Audit.Rows} {xs : List Nat} {d : List Audit.Bits} {i : Nat},
  Audit.Col.Closed rs xs d →
    ¬i ∈ xs → ∀ (v : Bool), Audit.Col.Closed rs xs (List.filter (fun x => x i == v) d)
```

### 0443 · [Audit.Col.splitLength](../MCSPAudit/Columns.lean#L68)

```lean
∀ (d : List Audit.Bits) (i : Nat),
  (List.filter (fun x => x i == false) d).length +
      (List.filter (fun x => x i == true) d).length =
    d.length
```

### 0444 · [Audit.Col.thin](../MCSPAudit/Columns.lean#L77)

```lean
∀ (rs : Audit.Rows) (xs : List Nat),
  xs.Nodup →
    ∀ (d : List Audit.Bits),
      (∃ x, x ∈ d) →
        Audit.Col.Closed rs xs d →
          ∀ (b : Nat),
            d.length ≤ 2 ^ b →
              ∃ ys,
                ys.Sublist xs ∧
                  xs.length ≤ ys.length + b ∧
                    (List.map (Audit.Col.column rs) ys).Nodup ∧
                      ¬[] ∈ List.map (Audit.Col.column rs) ys
```

### 0445 · [Audit.Col.sparse](../MCSPAudit/Columns.lean#L128)

```lean
∀ {α : Type} [DecidableEq α] (w : α → Nat) (z bank : List α),
  z.Nodup →
    (∀ (i : α), i ∈ z → 0 < w i) →
      (∀ (i : α), i ∈ z → w i = 1 → i ∈ bank) →
        2 * z.length ≤ (List.map w z).sum + bank.length
```

### 0446 · [Audit.Col.incl](../MCSPAudit/Columns.lean#L151)

```lean
∀ {α : Type} [DecidableEq α] {s t : List α}, s.Nodup → s ⊆ t → s.length ≤ t.length
```

### 0447 · [Audit.Col.splitVol](../MCSPAudit/Columns.lean#L161)

```lean
∀ (r : Audit.Row) (rs : Audit.Rows) (xs : List Nat),
  Audit.Col.volume (r :: rs) xs =
    Audit.Col.volume rs xs + (List.filter (fun i => Audit.Col.coeff i r) xs).length
```

### 0448 · [Audit.Col.volume_le](../MCSPAudit/Columns.lean#L170)

```lean
∀ (rs : Audit.Rows) (xs : List Nat), xs.Nodup → Audit.Col.volume rs xs ≤ Audit.load rs
```

### 0449 · [Audit.Col.distinct_le](../MCSPAudit/Columns.lean#L180)

```lean
∀ (rs : Audit.Rows) (xs : List Nat),
  xs.Nodup →
    (List.map (Audit.Col.column rs) xs).Nodup →
      ¬[] ∈ List.map (Audit.Col.column rs) xs → 2 * xs.length ≤ Audit.load rs + List.length rs
```

### 0450 · [Audit.Col.lower](../MCSPAudit/Columns.lean#L202)

```lean
∀ (rs : Audit.Rows) (ids : List Nat),
  ids.Nodup →
    ∀ (d : List Audit.Bits),
      (∃ x, x ∈ d) →
        Audit.Col.Closed rs ids d →
          ∀ (b : Nat),
            d.length ≤ 2 ^ b → 2 * ids.length ≤ Audit.load rs + List.length rs + 2 * b
```

## Early

[Module](../MCSPAudit/Early.lean) · 9 named theorems

### 0451 · [Audit.Early.normalize](../MCSPAudit/Early.lean#L6)

```lean
∀ (f : Bool → Bool → Bool),
  f false false = false →
    f true true = true →
      (f = fun x1 x2 => x1 && x2) ∨
        (f = fun x1 x2 => x1 || x2) ∨ (f = fun x x_1 => x) ∨ f = fun x y => y
```

### 0452 · [Audit.Early.capacities](../MCSPAudit/Early.lean#L20)

```lean
∀ (xs : Audit.Early.Moves),
  List.countP Audit.Early.both xs ≤ List.countP Prod.fst xs ∧
    List.countP Audit.Early.either xs ≤ List.countP Prod.fst xs + List.countP Prod.snd xs
```

### 0453 · [Audit.Early.restore](../MCSPAudit/Early.lean#L31)

```lean
∀ (xs ys : Audit.Early.Moves),
  Audit.Early.separated xs →
    Audit.Early.separated ys →
      List.countP Audit.Early.both xs - 1 + (List.countP Audit.Early.either ys - 1) ≤ 1
```

### 0454 · [Audit.Early.baseSlots](../MCSPAudit/Early.lean#L38)

```lean
∀ (D e m d0 d1 : Nat),
  m + 2 * D ≤ 2 * m + 2 * e + 2 * d0 + d1 → 2 * D ≤ 2 * e + m + (2 * d0 + d1)
```

### 0455 · [Audit.Early.changes](../MCSPAudit/Early.lean#L42)

```lean
∀ (D e m copy L Dw K : Nat),
  D + m + copy + Dw = 2 * m + 2 * e + copy + L → 2 * D ≤ 2 * e + m + K → Dw + K ≥ D + L
```

### 0456 · [Audit.Early.pairSign](../MCSPAudit/Early.lean#L47)

```lean
∀ (N W D Dw L K τ : Int),
  Dw + K ≥ D + L → τ = W - N + 2 * K → W - 2 * Dw ≤ N - 2 * D + τ - 2 * L
```

### 0457 · [Audit.Early.couplings](../MCSPAudit/Early.lean#L53)

```lean
∀ (W N K τ G L B E : Int),
  τ = W - N + 2 * K →
    0 ≤ K →
      0 ≤ L →
        0 ≤ G →
          G ≤ τ - 2 * L →
            2 * B ≤ -N + 2 * τ → -W + 2 * E ≤ 2 * B → 0 ≤ τ ∧ 2 * L ≤ τ ∧ 2 * E ≤ 3 * τ
```

### 0458 · [Audit.Early.rounding](../MCSPAudit/Early.lean#L61)

```lean
∀ (q c d eta M : Nat),
  d + eta = q * q →
    c * c ≤ d →
      2 * d * (d - c * c) ≤ M → M * M ≤ 12 * eta * (q * q) * M → q * q ≤ q * c + 13 * eta
```

### 0459 · [Audit.Early.weighted](../MCSPAudit/Early.lean#L88)

```lean
∀ (γ E U τ : Nat), 2 * (γ * E) ≤ 3 * τ → 2 * U ≤ 13 * E → 4 * (γ * U) ≤ 39 * τ
```

## Final

[Module](../MCSPAudit/Final.lean) · 7 named theorems

### 0460 · [Audit.XorBound.cancellations](../MCSPAudit/Final.lean#L6)

```lean
∀ (D Dw t e groups : Nat), Dw + D = 2 * e + t → D ≤ groups + e + t → D ≤ Dw + t + 2 * groups
```

### 0461 · [Audit.XorBound.branching](../MCSPAudit/Final.lean#L12)

```lean
∀ (s N k J E16 z : Int),
  12 * (N - k - z) ≤ E16 →
    E16 ≤ 12 * (s - N + k) - 3 * J → J ≤ 4 * (s - 2 * N) + 8 * k + 4 * z
```

### 0462 · [Audit.XorBound.edges](../MCSPAudit/Final.lean#L17)

```lean
∀ (s N k J u one m high : Int),
  u ≤ J + k →
    one ≤ u →
      one + 2 * m + 3 * high ≤ s + k - J →
        N = one + m + high → N ≤ m + (s - 2 * N) + 3 * k + J
```

### 0463 · [Audit.XorBound.graph](../MCSPAudit/Final.lean#L25)

```lean
∀ (F N D k J m u : Int),
  0 ≤ F → u ≤ J + k → N ≤ m + D + 3 * k + J → m ≤ F * u → N ≤ D + (3 + F) * k + (1 + F) * J
```

### 0464 · [Audit.XorBound.eliminate](../MCSPAudit/Final.lean#L32)

```lean
∀ (F N D k J z : Int),
  0 ≤ F →
    0 ≤ k →
      0 ≤ z →
        J ≤ 4 * D + 8 * k + 4 * z →
          N ≤ D + (3 + F) * k + (1 + F) * J → 4 * N ≤ (5 + 4 * F) * (4 * D + 9 * k + 4 * z)
```

### 0465 · [Audit.XorBound.combine](../MCSPAudit/Final.lean#L42)

```lean
∀ (N S a s k unit budget T : Nat),
  7 * a + 16 * N ≤ 8 * (S + budget) →
    8 * N + T ≤ 4 * s + 9 * k →
      s + a ≤ S → k ≤ 2 * a + unit → 280 * N + 7 * T ≤ 140 * S + 112 * budget + 63 * unit
```

### 0466 · [Audit.finiteReduction](../MCSPAudit/Final.lean#L54)

```lean
∀ (Ω A : List Audit.Bits) (ids : List Nat) (o : Audit.Program.Wire)
  (prog : List Audit.Program.Op) (short : Audit.Bits → Prop) (d : Audit.Bits)
  (f : Audit.Bits → Audit.Forest) (fs : Audit.Guards.Slots) (u : Audit.Bits → Nat)
  (zs : List Audit.Guards.Pair) (L : Audit.Bits → Audit.Bits → Nat)
  (N p b H original τ G : Nat),
  0 < Ω.length →
    Audit.Guards.Uniform Ω →
      Ω ⊆ A →
        (Audit.Local A ids fun x => Audit.Program.run o prog x = true) →
          A.length ≤ 2 ^ b →
            ids.Nodup →
              N ≤ ids.length + p →
                (∀ (x : Audit.Bits),
                    x ∈ Ω →
                      ∀ (y : Audit.Bits),
                        (∀ (part : Audit.Part), part ∈ f x → Audit.Part.holds x y part) →
                          Audit.Program.run o prog y = true) →
                  (∀ (x : Audit.Bits),
                      x ∈ Ω → (f x).cost + Audit.Program.ands prog ≤ prog.length) →
                    List.length fs ≤ Audit.Program.ands prog →
                      (∀ (z : List Audit.Guards.Frame),
                          z ∈ fs → Audit.Guards.Rich Ω (Audit.Guards.before none z)) →
                        (∀ (x : Audit.Bits),
                            x ∈ Ω →
                              ∃ ls,
                                List.Perm ls fs ∧
                                  Audit.Guards.Fits x (Audit.Guards.receipts x (f x)) ls) →
                          Audit.RepairData Ω f u H zs.length original →
                            (∀ (z : Audit.Guards.Pair),
                                z ∈ zs → Audit.Guards.Independent Ω [z.fst, z.snd]) →
                              2 * Audit.Guards.pairSum Ω L ≤ Ω.length * (Ω.length * τ) →
                                (∀ (x : Audit.Bits),
                                    x ∈ Ω →
                                      ∀ (y : Audit.Bits),
                                        y ∈ Ω →
                                          Audit.Guards.tests zs x y ≤
                                            L x y + 2 * u x + 2 * u y) →
                                  (∀ (v : Audit.Bits),
                                      short v →
                                        ∃ x,
                                          Audit.Program.run o prog (Audit.Program.add x v) ≠
                                            Audit.Program.run o prog x) →
                                    ((∀ (v : Audit.Bits),
                                          short v → ¬Audit.Program.Kernel o prog v) →
                                        8 * (Ω.length * N) + G ≤
                                          4 * (Ω.length * Audit.Program.xors prog) +
                                            9 *
                                              (Ω.length *
                                                (Audit.Program.ports o prog d).length)) →
                                      280 * (Ω.length * N) + 7 * G ≤
                                        140 * (Ω.length * prog.length) +
                                            112 *
                                              (2 * (Ω.length * p + Ω.length * b) +
                                                      3 * Ω.length +
                                                    25 * (Ω.length * H) +
                                                  44 * (Ω.length * τ) +
                                                423 * Audit.total Ω u) +
                                          63 * Ω.length
```

## Pitfalls

[Module](../MCSPAudit/Pitfalls.lean) · 3 named theorems

### 0467 · [Audit.Pitfalls.adaptive](../MCSPAudit/Pitfalls.lean#L14)

```lean
(Audit.Pitfalls.cube 5).length = 32 ∧
  List.countP (fun t => Audit.Pitfalls.ones (List.take 4 t) == 4) (Audit.Pitfalls.cube 5) =
      2 ∧
    List.countP (fun t => decide (4 ≤ Audit.Pitfalls.ones t)) (Audit.Pitfalls.cube 5) = 6
```

### 0468 · [Audit.Pitfalls.basis](../MCSPAudit/Pitfalls.lean#L23)

```lean
(∀ (x y : Audit.Bits),
    Audit.Agree x y Audit.Pitfalls.units ↔ Audit.Agree x y Audit.Pitfalls.dense) ∧
  Audit.price Audit.Pitfalls.units = 6 ∧
    Audit.price Audit.Pitfalls.dense = 8 ∧
      Audit.excess Audit.Pitfalls.units = 0 ∧ Audit.excess Audit.Pitfalls.dense = 1
```

### 0469 · [Audit.Pitfalls.singles_insufficient](../MCSPAudit/Pitfalls.lean#L42)

```lean
Audit.Pitfalls.checkEven Audit.Pitfalls.zero ∧
  (∀ (i : Nat),
      i ∈ [0, 1, 2] → ¬Audit.Pitfalls.checkEven (Audit.Col.flip Audit.Pitfalls.zero i)) ∧
    Audit.Pitfalls.checkEven (Audit.Col.flip (Audit.Col.flip Audit.Pitfalls.zero 0) 1) ∧
      (∀ (y : Audit.Bits),
          Audit.Agree Audit.Pitfalls.zero y [[0, 1, 2]] → Audit.Pitfalls.checkEven y) ∧
        Audit.price [[0, 1, 2]] < 2 * [0, 1, 2].length
```

## Price

[Module](../MCSPAudit/Price.lean) · 9 named theorems

### 0470 · [Audit.price_append](../MCSPAudit/Price.lean#L6)

```lean
∀ (a b : Audit.Rows), Audit.price (a ++ b) = Audit.price a + Audit.price b
```

### 0471 · [Audit.price_cons](../MCSPAudit/Price.lean#L8)

```lean
∀ (a : Audit.Row) (b : Audit.Rows), Audit.price (a :: b) = List.length a + 1 + Audit.price b
```

### 0472 · [Audit.load_mono](../MCSPAudit/Price.lean#L10)

```lean
∀ {ss rs : Audit.Rows}, List.Sublist ss rs → Audit.load ss ≤ Audit.load rs
```

### 0473 · [Audit.price_mono](../MCSPAudit/Price.lean#L15)

```lean
∀ {ss rs : Audit.Rows}, List.Sublist ss rs → Audit.price ss ≤ Audit.price rs
```

### 0474 · [Audit.Path.tighter](../MCSPAudit/Price.lean#L18)

```lean
∀ (R : Audit.Reducer) (x : Audit.Bits) (p : Audit.Path),
  Audit.price (Audit.Path.selected R x p) ≤ p.cost + 9 + 2 * Audit.Path.extra R x p
```

### 0475 · [Audit.Marked.tighter](../MCSPAudit/Price.lean#L50)

```lean
∀ (R : Audit.Reducer) (x : Audit.Bits) (m : Audit.Marked),
  Audit.price (Audit.Marked.rows R x m) + 9 ≤
    m.cost + 22 * m.marks + 2 * Audit.Marked.tails R x m
```

### 0476 · [Audit.Part.tighter](../MCSPAudit/Price.lean#L65)

```lean
∀ (R : Audit.Reducer) (x : Audit.Bits) (p : Audit.Part),
  Audit.price (Audit.Part.rows R x p) ≤
    p.cost + 3 * p.comparisons + 22 * p.marks + 2 * Audit.Part.extra R x p
```

### 0477 · [Audit.Forest.tighter](../MCSPAudit/Price.lean#L75)

```lean
∀ (R : Audit.Reducer) (x : Audit.Bits) (f : Audit.Forest),
  Audit.price (f.rows R x) ≤ f.cost + 3 * f.comparisons + 22 * f.marks + 2 * f.extra R x
```

### 0478 · [Audit.sharperAnchor](../MCSPAudit/Price.lean#L85)

```lean
∀ (A : List Audit.Bits) (ids : List Nat) (acc : Audit.Bits → Prop) (b : Nat),
  Audit.Local A ids acc →
    A.length ≤ 2 ^ b →
      ids.Nodup →
        ∀ (x : Audit.Bits),
          x ∈ A →
            ∀ (f : Audit.Forest) (R : Audit.Reducer),
              (∀ (y : Audit.Bits),
                  (∀ (p : Audit.Part), p ∈ f → Audit.Part.holds x y p) → acc y) →
                2 * ids.length ≤
                  f.cost + 2 * b + 3 * f.comparisons + 22 * f.marks + 2 * f.extra R x
```
