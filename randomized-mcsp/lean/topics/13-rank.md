# 13 · Informative replies and affine rank

[Catalogue](README.md) · [Guide](../README.md) · [Start in IJoint](../MCSPAudit/IJoint.lean)

25 modules · 67 theorems · Draft 11+

Track which answers refine the input partition and where width still enters.

The types below are pretty-printed from the imported Lean environment. Open a source line for local notation, definitions and the proof.

[IAddress](#iaddress) · [ICompile](#icompile) · [ICost](#icost) · [IDictionary](#idictionary) · [IDouble](#idouble) · [IExample](#iexample) · [IForest](#iforest) · [IInnovation](#iinnovation) · [IJoint](#ijoint) · [ILegal](#ilegal) · [ILocks](#ilocks) · [IMain](#imain) · [INetwork](#inetwork) · [IPair](#ipair) · [IPolicy](#ipolicy) · [IRank](#irank) · [IReduce](#ireduce) · [IScan](#iscan) · [ISchedule](#ischedule) · [ISpace](#ispace) · [ISupport](#isupport) · [ITests](#itests) · [ITie](#itie) · [IWide](#iwide) · [IXor](#ixor)

## IAddress

[Module](../MCSPAudit/IAddress.lean) · 4 named theorems

### 1023 · [Audit.IR.det_ok](../MCSPAudit/IAddress.lean#L10)

```lean
∀ {I : Audit.Row} (B : Nat) {a : Audit.Cut.Chunk},
  Audit.IR.ChOk I a → Audit.IR.ChOk I (Audit.Cut.detach B a)
```

### 1024 · [Audit.IR.chop_ok](../MCSPAudit/IAddress.lean#L21)

```lean
∀ {I : Audit.Row} (B : Nat) (t : Audit.Cut.Raw),
  Audit.IR.TreeOk I I t → Audit.IR.ChOk I (Audit.Cut.chop B t)
```

### 1025 · [Audit.IR.coords_ok](../MCSPAudit/IAddress.lean#L34)

```lean
∀ {I : Audit.Row} (t : Audit.Cut.Raw), Audit.IR.TreeOk I I t → Audit.Cut.coords t ⊆ I
```

### 1026 · [Audit.IR.address_ok](../MCSPAudit/IAddress.lean#L45)

```lean
∀ {I : Audit.Row} {o : Audit.Program.Wire} {p : Audit.O11.Prog},
  Audit.O11.usesIn o p ⊆ I →
    ∀ (B : Nat) (w : Audit.Repair.Guesses),
      (∀ (i : Nat), (w i).src ∈ I) →
        List.flatMap Audit.Repair.addresses (Audit.O11.prepared11 o p w B) ⊆ I
```

## ICompile

[Module](../MCSPAudit/ICompile.lean) · 1 named theorems

### 1027 · [Audit.IR.compile](../MCSPAudit/ICompile.lean#L7)

```lean
∀ {U : Audit.IR.Domain} {l : Audit.Row} {v s : Audit.Cut.Env}
  {seen C : List Audit.Packing.Signal} {D : Nat} {p : Audit.O11.Prog}
  (o : Audit.Program.Wire),
  Audit.IR.State U l v s seen →
    Audit.IR.Schedule U D C p s seen →
      ∃ r t,
        Audit.O11.S t = Audit.O11.S p ∧
          Audit.O11.queries t ≤ Audit.IR.debt U l v C ∧
            Audit.O11.arity t ≤ D * Audit.O11.queries t ∧
              Audit.O11.usesIn r t ⊆ l ∧
                ∀ (x : Audit.Bits), U x → Audit.O11.eval r t (v x) = Audit.O11.eval o p (s x)
```

## ICost

[Module](../MCSPAudit/ICost.lean) · 2 named theorems

### 1028 · [Audit.IR.clean_excess](../MCSPAudit/ICost.lean#L10)

```lean
∀ (o : Audit.Program.Wire) (p : Audit.O11.Prog),
  Audit.O11.excess (Audit.O11.clean o p) ≤ Audit.O11.excess p
```

### 1029 · [Audit.IR.pass](../MCSPAudit/ICost.lean#L20)

```lean
∀ {U : Audit.IR.Domain} {ids : Audit.Row} {c r : Audit.O11.Coin}
  {D m M w N P b R B j F t h u : Nat} {d L : Int},
  Audit.IR.Reduction U ids c r D m →
    m ≤ M →
      0 < d →
        d ≤ L →
          Audit.IR.Budget D M w →
            Audit.X7.Threshold N P b R B j F (t + w) h u d L →
              Audit.O11.Limit N P b R B j F t h u (Audit.O11.arity (Audit.O11.trimmed r))
                (Audit.O11.queries (Audit.O11.trimmed r)) d L
```

## IDictionary

[Module](../MCSPAudit/IDictionary.lean) · 6 named theorems

### 1030 · [Audit.IR.Have.flip](../MCSPAudit/IDictionary.lean#L25)

```lean
∀ {U : Audit.IR.Domain} {l : Audit.Row} {v : Audit.Cut.Env} {f g : Audit.Packing.Signal},
  Audit.IR.Have U l v g → Audit.IR.Same U f g → Audit.IR.Have U l v f
```

### 1031 · [Audit.IR.Same.rev](../MCSPAudit/IDictionary.lean#L33)

```lean
∀ {U : Audit.IR.Domain} {f g : Audit.Packing.Signal},
  Audit.IR.Same U f g → Audit.IR.Same U g f
```

### 1032 · [Audit.IR.extend](../MCSPAudit/IDictionary.lean#L37)

```lean
∀ {U : Audit.IR.Domain} {l : Audit.Row} {v : Audit.Cut.Env} (t : Audit.O11.Inst),
  ¬t.dst ∈ l →
    Audit.IR.Ext U l (t.dst :: l) v (Audit.IR.advance v t) ∧
      Audit.IR.Have U (t.dst :: l) (Audit.IR.advance v t) (Audit.IR.signal v t)
```

### 1033 · [Audit.IR.replace](../MCSPAudit/IDictionary.lean#L49)

```lean
∀ {U : Audit.IR.Domain} {l m : Audit.Row} {v s w : Audit.Cut.Env},
  Audit.IR.Models U l v s →
    Audit.IR.Ext U l m v w →
      ∀ {g : Audit.O11.Inst},
        Audit.IR.Have U m w (Audit.IR.signal s g) →
          Audit.IR.Models U m w (Audit.IR.advance s g)
```

### 1034 · [Audit.IR.debt_le](../MCSPAudit/IDictionary.lean#L56)

```lean
∀ {U : Audit.IR.Domain} {l m : Audit.Row} {v w : Audit.Cut.Env},
  Audit.IR.Ext U l m v w →
    ∀ (C : List Audit.Packing.Signal), Audit.IR.debt U m w C ≤ Audit.IR.debt U l v C
```

### 1035 · [Audit.IR.decrease](../MCSPAudit/IDictionary.lean#L64)

```lean
∀ {U : Audit.IR.Domain} {l m : Audit.Row} {v w : Audit.Cut.Env}
  {C : List Audit.Packing.Signal} {f : Audit.Packing.Signal},
  Audit.IR.Ext U l m v w →
    Audit.IR.Pays U l v C f →
      ¬Audit.IR.Have U l v f →
        Audit.IR.Have U m w f → Audit.IR.debt U m w C < Audit.IR.debt U l v C
```

## IDouble

[Module](../MCSPAudit/IDouble.lean) · 2 named theorems

### 1036 · [Audit.IR.Pool.weaken](../MCSPAudit/IDouble.lean#L23)

```lean
∀ {U : Audit.IR.Domain} {h B P : List Audit.Packing.Signal},
  Audit.IR.Pool U h B P → ∀ (f : Audit.Packing.Signal), Audit.IR.Pool U (f :: h) B P
```

### 1037 · [Audit.IR.double](../MCSPAudit/IDouble.lean#L27)

```lean
∀ {U : Audit.IR.Domain} {h B P : List Audit.Packing.Signal} {f : Audit.Packing.Signal},
  Audit.IR.Pool U h B P →
    Audit.IR.Amb U h f →
      Audit.IR.Span U B f → ∃ Q, Audit.IR.Pool U (f :: h) B Q ∧ Q.length = P.length * 2
```

## IExample

[Module](../MCSPAudit/IExample.lean) · 2 named theorems

### 1038 · [Audit.IR.fan_many](../MCSPAudit/IExample.lean#L15)

```lean
∀ (t : Audit.IR.Tap) (w : Audit.Repair.Guesses) (n i j : Nat) (s : Audit.Cut.Env),
  Audit.Cut.uses 0
        (Audit.IR.grove t { src := 2, sign := false } w (Audit.IR.useMany n) i j s) =
      n ∧
    Audit.IR.fixedLeaves t { src := 2, sign := false } w (Audit.IR.useMany n) i j s = 0
```

### 1039 · [Audit.IR.unbounded_marks](../MCSPAudit/IExample.lean#L26)

```lean
∀ (n : Nat) (t : Audit.IR.Tap) (w : Audit.Repair.Guesses),
  Audit.IR.AllRank (fun x => True) 2 [Audit.IR.signal id (Audit.O11.Inst.ask Audit.IR.first)]
      (Audit.IR.exampleProg n) id ∧
    Audit.O11.arity (Audit.IR.exampleProg n) = 2 ∧
      Audit.O11.queries (Audit.IR.exampleProg n) = 1 ∧
        Audit.IR.fixedLeaves t { src := 2, sign := false } w (Audit.IR.exampleProg n) 0 0 id =
          n
```

## IForest

[Module](../MCSPAudit/IForest.lean) · 3 named theorems

### 1040 · [Audit.IR.anchor](../MCSPAudit/IForest.lean#L17)

```lean
∀ (t : Audit.IR.Tap) (o : Audit.Program.Wire) (w : Audit.Repair.Guesses) (p : Audit.O11.Prog)
  (i j : Nat) (s : Audit.Cut.Env) (x : Audit.Bits),
  Audit.Cut.Sat x x (s x) (Audit.IR.grove t o w p i j s)
```

### 1041 · [Audit.IR.recover](../MCSPAudit/IForest.lean#L28)

```lean
∀ {U : Audit.IR.Domain} {t : Audit.IR.Tap} {p : Audit.O11.Prog} {s : Audit.Cut.Env}
  {h : List Audit.Packing.Signal},
  Audit.IR.Tracks U t p s h →
    ∀ (o : Audit.Program.Wire) (w : Audit.Repair.Guesses) (i j : Nat) (x y : Audit.Bits),
      U x →
        U y →
          (∀ (a : Audit.Packing.Signal), a ∈ h → a x = a y) →
            Audit.Cut.Sat x y (s y) (Audit.IR.grove t o w p i j s) →
              Audit.O11.eval o p (s y) = Audit.O11.eval o p (s x)
```

### 1042 · [Audit.IR.inventory_ok](../MCSPAudit/IForest.lean#L61)

```lean
∀ (t : Audit.IR.Tap) (o : Audit.Program.Wire) (w : Audit.Repair.Guesses) (p : Audit.O11.Prog)
  (i j : Nat) (s : Audit.Cut.Env),
  (Audit.Cut.inventory (Audit.IR.grove t o w p i j s)).Perm
    (Audit.Cut.source (Audit.O11.ordinary p) j)
```

## IInnovation

[Module](../MCSPAudit/IInnovation.lean) · 3 named theorems

### 1043 · [Audit.IR.growth](../MCSPAudit/IInnovation.lean#L14)

```lean
∀ {U : Audit.IR.Domain} {W : Nat} {B : List Audit.Packing.Signal} {p : Audit.O11.Prog}
  {s : Audit.Cut.Env} {h P : List Audit.Packing.Signal},
  Audit.IR.AllRank U W B p s →
    Audit.IR.Pool U h B P → P.length * 2 ^ Audit.IR.countNew U p s h ≤ 2 ^ B.length
```

### 1044 · [Audit.IR.new_le_rank](../MCSPAudit/IInnovation.lean#L33)

```lean
∀ {U : Audit.IR.Domain} {W : Nat} {B : List Audit.Packing.Signal} {p : Audit.O11.Prog}
  {s : Audit.Cut.Env}, Audit.IR.AllRank U W B p s → Audit.IR.countNew U p s [] ≤ B.length
```

### 1045 · [Audit.IR.traffic](../MCSPAudit/IInnovation.lean#L43)

```lean
∀ {U : Audit.IR.Domain} {t : Audit.IR.Tap} {W : Nat} {B : List Audit.Packing.Signal}
  {p : Audit.O11.Prog} {s : Audit.Cut.Env} {h : List Audit.Packing.Signal},
  Audit.IR.AllRank U W B p s →
    Audit.IR.Tracks U t p s h → Audit.IR.width t p ≤ W * Audit.IR.countNew U p s h
```

## IJoint

[Module](../MCSPAudit/IJoint.lean) · 2 named theorems

### 1046 · [Audit.IR.all_to_rank](../MCSPAudit/IJoint.lean#L7)

```lean
∀ {U : Audit.IR.Domain} {W : Nat} {B : List Audit.Packing.Signal} {p : Audit.O11.Prog}
  {s : Audit.Cut.Env} {l : List Audit.Packing.Signal},
  Audit.IR.AllRank U W B p s → Audit.IR.RankOn U W B p s l
```

### 1047 · [Audit.IR.joint](../MCSPAudit/IJoint.lean#L18)

```lean
∀ {U : Audit.IR.Domain} {W : Nat} {basis : List Audit.Packing.Signal} {p : Audit.O11.Prog},
  Audit.IR.AllRank U W basis p id →
    ∀ (o : Audit.Program.Wire) (x y : Audit.Bits) (ids P : Audit.Row) (Y : List Audit.Bits)
      (R b s r F j : Nat),
      List.Nodup ids →
        (∀ (i : Nat), x i ≠ y i → i ∈ ids) →
          x ∈ Y →
            y ∈ Y →
              Audit.O11.eval o p x = true →
                Audit.O11.eval o p y = true →
                  (Audit.Packing.ShortLocal Y ids P R fun z => Audit.O11.eval o p z = true) →
                    Y.length < 2 ^ (b + 1) →
                      2 * (Audit.O11.S p + W * Audit.IR.countNew U p id []) * b <
                          (s + 1) * (s + 1) →
                        U x →
                          U y →
                            (∀ (c : Bool) (d : Audit.Bits),
                                U (Audit.Packing.mix c d id x y)) →
                              (∀ (d : Audit.Bits),
                                  Audit.X7.Short ids r d →
                                    ∃ v,
                                      U v ∧
                                        U (Audit.Program.add v d) ∧
                                          Audit.O11.eval o p (Audit.Program.add v d) ≠
                                            Audit.O11.eval o p v) →
                                2 ≤ r →
                                  2 * j ≤ r →
                                    List.length ids < F ^ j →
                                      1 ≤ F →
                                        have m := Audit.IR.countNew U p id [];
                                        ∃ t,
                                          Audit.IR.Tracks U t p id [] ∧
                                            Audit.IR.width t p ≤ W * m ∧
                                              m ≤ basis.length ∧
                                                2 * Audit.Packing.dist ids x y +
                                                        Audit.IR.binOut p x y +
                                                      Audit.O11.losses p x y ≤
                                                    Audit.IR.binPins p x y + 2 * (W * m) +
                                                      Audit.Packing.K (List.length ids)
                                                        (List.length P) R b s ∧
                                                  Audit.X7.Bound (List.length ids)
                                                      (Audit.O11.X p)
                                                      (2 * Audit.O11.A p +
                                                          Audit.IR.width t p +
                                                        1)
                                                      r F ∧
                                                    ∀ (w : Audit.Repair.Guesses) (B : Nat),
                                                      0 < B →
                                                        have ts :=
                                                          Audit.IR.grove t o w p 0 0 id;
                                                        have ps := Audit.Cut.splitAll B ts;
                                                        have H := ps.length - List.length ts;
                                                        B * H ≤ Audit.O11.S p ∧
                                                          Audit.Repair.excepts.sum x x x x
                                                                ps =
                                                              Audit.IR.width t p + 1 + H ∧
                                                            Audit.Repair.pins.sum x x x x ps =
                                                                Audit.IR.fixedLeaves t o w p 0
                                                                    0 id +
                                                                  H ∧
                                                              (Audit.Cut.inventory ps).Perm
                                                                  (Audit.Cut.source
                                                                    (Audit.O11.ordinary p)
                                                                    0) ∧
                                                                ∀ (z : Audit.Bits),
                                                                  U z →
                                                                    (∀ (part : Audit.Part),
                                                                        part ∈
                                                                            Audit.Cut.prune x
                                                                              (Audit.Cut.forest
                                                                                x ps) →
                                                                          Audit.Part.holds x z
                                                                            part) →
                                                                      Audit.O11.eval o p z =
                                                                        Audit.O11.eval o p x
```

## ILegal

[Module](../MCSPAudit/ILegal.lean) · 2 named theorems

### 1048 · [Audit.IR.subst_ok](../MCSPAudit/ILegal.lean#L16)

```lean
∀ {I l : Audit.Row} {j : Nat} {v : Audit.Cut.Raw} {ts : Audit.Cut.Grove},
  Audit.IR.TreeOk I l v →
    Audit.IR.ForestOk I (j :: l) ts → Audit.IR.ForestOk I l (Audit.Cut.plug j v ts)
```

### 1049 · [Audit.IR.forest_ok](../MCSPAudit/ILegal.lean#L30)

```lean
∀ {I l : Audit.Row} (o : Audit.Program.Wire) (w : Audit.Repair.Guesses),
  (∀ (i : Nat), (w i).src ∈ I) →
    ∀ (p : Audit.O11.Prog),
      Audit.O11.usesIn o p ⊆ l →
        ∀ (i j : Nat) (s : Audit.Cut.Env),
          Audit.IR.ForestOk I l (Audit.O11.growForest o w p i j s)
```

## ILocks

[Module](../MCSPAudit/ILocks.lean) · 2 named theorems

### 1050 · [Audit.IR.exact_locks](../MCSPAudit/ILocks.lean#L16)

```lean
∀ (t : Audit.IR.Tap) (o : Audit.Program.Wire) (w : Audit.Repair.Guesses) (p : Audit.O11.Prog)
  (i j : Nat) (s : Audit.Cut.Env) (x : Audit.Bits),
  Audit.Repair.excepts.sum x x (s x) (s x) (Audit.IR.grove t o w p i j s) =
      Audit.IR.width t p + 1 ∧
    Audit.Repair.pins.sum x x (s x) (s x) (Audit.IR.grove t o w p i j s) =
      Audit.IR.fixedLeaves t o w p i j s
```

### 1051 · [Audit.IR.affine](../MCSPAudit/ILocks.lean#L42)

```lean
∀ {U : Audit.IR.Domain} {t : Audit.IR.Tap} {p : Audit.O11.Prog},
  Audit.IR.Tracks U t p id [] →
    ∀ (o : Audit.Program.Wire) (w : Audit.Repair.Guesses) {B : Nat},
      0 < B →
        ∀ (x : Audit.Bits),
          U x →
            have ts := Audit.IR.grove t o w p 0 0 id;
            have ps := Audit.Cut.splitAll B ts;
            have H := ps.length - List.length ts;
            B * H ≤ Audit.O11.S p ∧
              Audit.Repair.excepts.sum x x x x ps = Audit.IR.width t p + 1 + H ∧
                Audit.Repair.pins.sum x x x x ps = Audit.IR.fixedLeaves t o w p 0 0 id + H ∧
                  (Audit.Cut.inventory ps).Perm (Audit.Cut.source (Audit.O11.ordinary p) 0) ∧
                    ∀ (y : Audit.Bits),
                      U y →
                        (∀ (part : Audit.Part),
                            part ∈ Audit.Cut.prune x (Audit.Cut.forest x ps) →
                              Audit.Part.holds x y part) →
                          Audit.O11.eval o p y = Audit.O11.eval o p x
```

## IMain

[Module](../MCSPAudit/IMain.lean) · 3 named theorems

### 1052 · [Audit.IR.restrict_schedule](../MCSPAudit/IMain.lean#L6)

```lean
∀ {U V : Audit.IR.Domain} {D : Nat} {C : List Audit.Packing.Signal} {p : Audit.O11.Prog}
  {s : Audit.Cut.Env} {l : List Audit.Packing.Signal},
  (∀ (x : Audit.Bits), V x → U x) →
    Audit.IR.Schedule U D C p s l → Audit.IR.Schedule V D C p s l
```

### 1053 · [Audit.IR.mcsp_classes](../MCSPAudit/IMain.lean#L32)

```lean
∀ {ids : Audit.Row} {R r b : Nat} {β F : Type} {inputs : List Audit.Bits}
  {s k n w m h J M d u t j H B L : Nat} {K : Audit.C8.Projection.Arithmetic F} {X : Nat → F}
  {v : Fin m → Audit.Spec.Test.Column} {E : Audit.C8.Code (Fin m) β} {G : Audit.C8.Grid β},
  Audit.Sampling.Source ids inputs v k (2 * B + 1) K X →
    Audit.C8.Fast m h J M G E d →
      Audit.C8.Cost E n →
        Audit.Sampling.innerCost k n G.pts.length ≤ s →
          3 ≤ B →
            Audit.Sampling.countBound inputs.length s < 2 ^ (b + 1) →
              b * r < List.length ids →
                ∀ (seeds : List Audit.O11.Coin) {e M0 Z W : Nat},
                  Audit.Sampling.testBound (List.length ids) inputs.length s R r * e <
                      seeds.length →
                    (∀ (x : Audit.Bits),
                        Audit.X7.supported ids x →
                          List.countP
                              (fun c =>
                                Audit.O11.runCoin c x != Audit.Sampling.mcsp ids inputs s x)
                              seeds ≤
                            e) →
                      (∀ (c : Audit.O11.Coin), c ∈ seeds → Audit.O11.S c.snd ≤ M0) →
                        (∀ (c : Audit.O11.Coin),
                            c ∈ seeds →
                              ∃ C,
                                C.length ≤ Z ∧
                                  Audit.IR.Schedule (Audit.X7.supported ids) W C c.snd id
                                    []) →
                          2 ≤ R →
                            2 ≤ r →
                              2 * j ≤ r →
                                List.length ids < L ^ j →
                                  1 ≤ L →
                                    Audit.X7.Threshold (List.length ids) 0 b R B r L (t + w) H
                                        u (↑d) (Audit.Spec.mass (Audit.C8.columns G E v)) →
                                      Audit.IR.Budget W Z w → 2 * List.length ids + t < M0
```

### 1054 · [Audit.IR.mcsp_rank](../MCSPAudit/IMain.lean#L52)

```lean
∀ {ids : Audit.Row} {R r b : Nat} {β F : Type} {inputs : List Audit.Bits}
  {s k n w m h J M d u t j H B L : Nat} {K : Audit.C8.Projection.Arithmetic F} {X : Nat → F}
  {v : Fin m → Audit.Spec.Test.Column} {E : Audit.C8.Code (Fin m) β} {G : Audit.C8.Grid β},
  Audit.Sampling.Source ids inputs v k (2 * B + 1) K X →
    Audit.C8.Fast m h J M G E d →
      Audit.C8.Cost E n →
        Audit.Sampling.innerCost k n G.pts.length ≤ s →
          3 ≤ B →
            Audit.Sampling.countBound inputs.length s < 2 ^ (b + 1) →
              b * r < List.length ids →
                ∀ (seeds : List Audit.O11.Coin) {e M0 Z W : Nat},
                  Audit.Sampling.testBound (List.length ids) inputs.length s R r * e <
                      seeds.length →
                    (∀ (x : Audit.Bits),
                        Audit.X7.supported ids x →
                          List.countP
                              (fun c =>
                                Audit.O11.runCoin c x != Audit.Sampling.mcsp ids inputs s x)
                              seeds ≤
                            e) →
                      (∀ (c : Audit.O11.Coin), c ∈ seeds → Audit.O11.S c.snd ≤ M0) →
                        (∀ (c : Audit.O11.Coin),
                            c ∈ seeds →
                              ∃ B0,
                                B0.length ≤ Z ∧
                                  Audit.IR.RankOn (Audit.X7.supported ids) W B0 c.snd id []) →
                          2 ≤ R →
                            2 ≤ r →
                              2 * j ≤ r →
                                List.length ids < L ^ j →
                                  1 ≤ L →
                                    Audit.X7.Threshold (List.length ids) 0 b R B r L (t + w) H
                                        u (↑d) (Audit.Spec.mass (Audit.C8.columns G E v)) →
                                      Audit.IR.Budget W (2 ^ Z - 1) w →
                                        2 * List.length ids + t < M0
```

## INetwork

[Module](../MCSPAudit/INetwork.lean) · 2 named theorems

### 1055 · [Audit.IR.cut_rules](../MCSPAudit/INetwork.lean#L18)

```lean
∀ {c : Bool} {d : Audit.Bits} {u v : Audit.Packing.Rules},
  Audit.Packing.solves c (u ++ v) d → Audit.Packing.solves c u d ∧ Audit.Packing.solves c v d
```

### 1056 · [Audit.IR.network](../MCSPAudit/INetwork.lean#L22)

```lean
∀ {U : Audit.IR.Domain} {t : Audit.IR.Tap} {o : Audit.Program.Wire} {p : Audit.O11.Prog}
  {s : Audit.Cut.Env} {h : List Audit.Packing.Signal} {x y : Audit.Bits} {a : Nat}
  {f : Nat → Nat} {v : List Nat},
  Audit.IR.Tracks U t p s h →
    U x →
      U y →
        a ∈ v →
          v.Nodup →
            Audit.Packing.domain (s x) (s y) f v →
              Audit.O11.eval o p (s y) = Audit.O11.eval o p (s x) →
                ∃ w rs, Audit.IR.Net U t o p s h x y a f v w rs
```

## IPair

[Module](../MCSPAudit/IPair.lean) · 2 named theorems

### 1057 · [Audit.IR.diagonal](../MCSPAudit/IPair.lean#L7)

```lean
∀ (p : Audit.O11.Prog) (x : Audit.Bits),
  Audit.IR.binOut p x x = 0 ∧ Audit.O11.losses p x x = 0
```

### 1058 · [Audit.IR.pair_bound](../MCSPAudit/IPair.lean#L18)

```lean
∀ {U : Audit.IR.Domain} {t : Audit.IR.Tap} (o : Audit.Program.Wire) (p : Audit.O11.Prog)
  (x y : Audit.Bits) (ids P : Audit.Row) (A : List Audit.Bits) (R b s n : Nat),
  List.Nodup ids →
    (∀ (i : Nat), x i ≠ y i → i ∈ ids) →
      x ∈ A →
        y ∈ A →
          Audit.O11.eval o p x = true →
            Audit.O11.eval o p y = true →
              (Audit.Packing.ShortLocal A ids P R fun z => Audit.O11.eval o p z = true) →
                A.length < 2 ^ (b + 1) →
                  2 * (Audit.O11.S p + n) * b < (s + 1) * (s + 1) →
                    Audit.IR.Tracks U t p id [] →
                      Audit.IR.width t p ≤ n →
                        U x →
                          U y →
                            (∀ (c : Bool) (d : Audit.Bits),
                                U (Audit.Packing.mix c d id x y)) →
                              2 * Audit.Packing.dist ids x y + Audit.IR.binOut p x y +
                                  Audit.O11.losses p x y ≤
                                Audit.IR.binPins p x y + 2 * n +
                                  Audit.Packing.K (List.length ids) (List.length P) R b s
```

## IPolicy

[Module](../MCSPAudit/IPolicy.lean) · 3 named theorems

### 1059 · [Audit.IR.tracks_ext](../MCSPAudit/IPolicy.lean#L19)

```lean
∀ {U : Audit.IR.Domain} {t u : Audit.IR.Tap} {p : Audit.O11.Prog} {s : Audit.Cut.Env}
  {h : List Audit.Packing.Signal},
  Audit.IR.Tracks U t p s h →
    (∀ (z : Audit.O11.Prog), List.length z < List.length p → t z = u z) →
      Audit.IR.Tracks U u p s h
```

### 1060 · [Audit.IR.tracking](../MCSPAudit/IPolicy.lean#L29)

```lean
∀ (U : Audit.IR.Domain) (p : Audit.O11.Prog) (s : Audit.Cut.Env)
  (h : List Audit.Packing.Signal), ∃ t, Audit.IR.Tracks U t p s h
```

### 1061 · [Audit.IR.silent](../MCSPAudit/IPolicy.lean#L42)

```lean
∀ {U : Audit.IR.Domain} {t : Audit.IR.Tap} {p : Audit.O11.Prog} {s : Audit.Cut.Env}
  {h : List Audit.Packing.Signal},
  Audit.IR.Tracks U t p s h →
    ∀ (o : Audit.Program.Wire) (x y : Audit.Bits),
      U x →
        U y →
          (∀ (f : Audit.Packing.Signal), f ∈ h → f x = f y) →
            ∀ (d : Audit.Bits),
              s y = Audit.Program.add (s x) d →
                (∀ (b : Bool), b ∈ Audit.IR.scan t o p d → b = false) →
                  Audit.O11.eval o p (s y) = Audit.O11.eval o p (s x)
```

## IRank

[Module](../MCSPAudit/IRank.lean) · 3 named theorems

### 1062 · [Audit.IR.sums_size](../MCSPAudit/IRank.lean#L20)

```lean
∀ (B : List Audit.Packing.Signal), (Audit.IR.sums B).length + 1 = 2 ^ B.length
```

### 1063 · [Audit.IR.sums_mem](../MCSPAudit/IRank.lean#L27)

```lean
∀ {a B : List Audit.Packing.Signal},
  a.Sublist B → a ≠ [] → Audit.IR.parityOf a ∈ Audit.IR.sums B
```

### 1064 · [Audit.IR.schedule_of_rank](../MCSPAudit/IRank.lean#L50)

```lean
∀ {U : Audit.IR.Domain} {D : Nat} {B : List Audit.Packing.Signal} {p : Audit.O11.Prog}
  {s : Audit.Cut.Env} {l : List Audit.Packing.Signal},
  Audit.IR.RankOn U D B p s l → Audit.IR.Schedule U D (Audit.IR.sums B) p s l
```

## IReduce

[Module](../MCSPAudit/IReduce.lean) · 2 named theorems

### 1065 · [Audit.IR.reduce](../MCSPAudit/IReduce.lean#L15)

```lean
∀ {U : Audit.IR.Domain} {D : Nat} {ids : Audit.Row} {C : List Audit.Packing.Signal},
  ids ≠ [] →
    (∀ (x : Audit.Bits), U x → Audit.X7.supported ids x) →
      ∀ (c : Audit.O11.Coin),
        Audit.IR.Schedule U D C c.snd id [] → ∃ r, Audit.IR.Reduction U ids c r D C.length
```

### 1066 · [Audit.IR.clean_uses](../MCSPAudit/IReduce.lean#L47)

```lean
∀ (o : Audit.Program.Wire) (p : Audit.O11.Prog),
  Audit.O11.usesIn o (Audit.O11.clean o p) ⊆ Audit.O11.usesIn o p
```

## IScan

[Module](../MCSPAudit/IScan.lean) · 2 named theorems

### 1067 · [Audit.IR.scan_size](../MCSPAudit/IScan.lean#L22)

```lean
∀ (tap : Audit.IR.Tap) (o : Audit.Program.Wire) (p : Audit.O11.Prog) (d : Audit.Bits),
  (Audit.IR.scan tap o p d).length = 2 * Audit.O11.A p + Audit.IR.width tap p + 1
```

### 1068 · [Audit.IR.compileScan](../MCSPAudit/IScan.lean#L35)

```lean
∀ (tap : Audit.IR.Tap) (ids : Audit.Row),
  List.Nodup ids →
    ∀ (o : Audit.Program.Wire) (p : Audit.O11.Prog) (pool : Audit.Packing.Signal → Prop),
      (∀ (f : Audit.Packing.Signal), Audit.X7.Base ids f → pool f) →
        (∀ (f : Audit.Packing.Signal), pool f → Audit.X7.Valid ids f) →
          ∀ (s : Nat → Audit.Packing.Signal),
            (∀ (i : Nat), pool (s i)) →
              ∀ (out : Audit.X7.Forms),
                (∀ (f : Audit.Packing.Signal), f ∈ out → pool f) →
                  ∃ fs,
                    Audit.X7.Can (Audit.X7.Heavy ids) pool (Audit.O11.X p) fs ∧
                      (∀ (f : Audit.Packing.Signal), f ∈ fs → Audit.Spec.Test.Linear f) ∧
                        ∀ (x : Audit.Bits),
                          List.map (fun f => f x) fs =
                            List.map (fun f => f x) out ++
                              Audit.IR.scan tap o p fun i => s i x
```

## ISchedule

[Module](../MCSPAudit/ISchedule.lean) · 5 named theorems

### 1069 · [Audit.IR.recall](../MCSPAudit/ISchedule.lean#L27)

```lean
∀ {U : Audit.IR.Domain} {l : Audit.Row} {v s : Audit.Cut.Env}
  {seen : List Audit.Packing.Signal} {f : Audit.Packing.Signal},
  Audit.IR.State U l v s seen → Audit.IR.Old U s seen f → Audit.IR.Have U l v f
```

### 1070 · [Audit.IR.update](../MCSPAudit/ISchedule.lean#L33)

```lean
∀ {U : Audit.IR.Domain} {l : Audit.Row} {v s : Audit.Cut.Env}
  {seen : List Audit.Packing.Signal} {m : Audit.Row} {w : Audit.Cut.Env},
  Audit.IR.State U l v s seen →
    Audit.IR.Ext U l m v w →
      ∀ {g : Audit.O11.Inst},
        Audit.IR.Have U m w (Audit.IR.signal s g) →
          Audit.IR.State U m w (Audit.IR.advance s g) (Audit.IR.signal s g :: seen)
```

### 1071 · [Audit.IR.emit](../MCSPAudit/ISchedule.lean#L42)

```lean
∀ {U : Audit.IR.Domain} {l : Audit.Row} {v s : Audit.Cut.Env}
  {seen : List Audit.Packing.Signal},
  Audit.IR.State U l v s seen →
    ∀ (g t : Audit.O11.Inst),
      ¬t.dst ∈ l →
        (∀ (x : Audit.Bits), U x → Audit.IR.signal v t x = Audit.IR.signal s g x) →
          Audit.IR.State U (t.dst :: l) (Audit.IR.advance v t) (Audit.IR.advance s g)
            (Audit.IR.signal s g :: seen)
```

### 1072 · [Audit.IR.prepend](../MCSPAudit/ISchedule.lean#L49)

```lean
∀ {l : Audit.Row} {o : Audit.Program.Wire} {p : Audit.O11.Prog} {g : Audit.O11.Inst},
  g.args ⊆ l → Audit.O11.usesIn o p ⊆ g.dst :: l → Audit.O11.usesIn o (g :: p) ⊆ l
```

### 1073 · [Audit.IR.lift_cover](../MCSPAudit/ISchedule.lean#L59)

```lean
∀ {U : Audit.IR.Domain} {s : Audit.Cut.Env} {seen C : List Audit.Packing.Signal} {D : Nat}
  {p : Audit.O11.Prog}, Audit.IR.Covers U D C p s → Audit.IR.Schedule U D C p s seen
```

## ISpace

[Module](../MCSPAudit/ISpace.lean) · 3 named theorems

### 1074 · [Audit.IR.cube_size](../MCSPAudit/ISpace.lean#L11)

```lean
∀ (B : List Audit.Packing.Signal), (Audit.IR.cube B).length = 2 ^ B.length
```

### 1075 · [Audit.IR.cube_sub](../MCSPAudit/ISpace.lean#L16)

```lean
∀ {l B : List Audit.Packing.Signal}, l.Sublist B → Audit.IR.parityOf l ∈ Audit.IR.cube B
```

### 1076 · [Audit.IR.cube_closed](../MCSPAudit/ISpace.lean#L22)

```lean
∀ {a b : Audit.Packing.Signal} {B : List Audit.Packing.Signal},
  a ∈ Audit.IR.cube B → b ∈ Audit.IR.cube B → Audit.IR.combine a b ∈ Audit.IR.cube B
```

## ISupport

[Module](../MCSPAudit/ISupport.lean) · 3 named theorems

### 1077 · [Audit.IR.default_width](../MCSPAudit/ISupport.lean#L23)

```lean
∀ {U : Audit.IR.Domain} {s : Audit.Cut.Env} {D : Nat} (q : Audit.O11.Query),
  List.length q.args ≤ D → Audit.IR.Narrow U D s (Audit.IR.signal s (Audit.O11.Inst.ask q))
```

### 1078 · [Audit.IR.support_query](../MCSPAudit/ISupport.lean#L27)

```lean
∀ {U : Audit.IR.Domain} {l : Audit.Row} {v s : Audit.Cut.Env} {D : Nat}
  {f : Audit.Packing.Signal},
  Audit.IR.Models U l v s →
    Audit.IR.Narrow U D s f →
      ∀ (b : Nat),
        ∃ q,
          q.dst = b ∧
            q.args ⊆ l ∧
              List.length q.args ≤ D ∧
                ∀ (x : Audit.Bits), U x → Audit.IR.signal v (Audit.O11.Inst.ask q) x = f x
```

### 1079 · [Audit.IR.support_gate](../MCSPAudit/ISupport.lean#L57)

```lean
∀ {U : Audit.IR.Domain} {l : Audit.Row} {v s : Audit.Cut.Env},
  Audit.IR.Models U l v s →
    ∀ (g : Audit.Program.Op) (b : Nat),
      ∃ t,
        t.dst = b ∧
          (Audit.O11.Inst.bin t).args ⊆ l ∧
            ∀ (x : Audit.Bits),
              U x →
                Audit.IR.signal v (Audit.O11.Inst.bin t) x =
                  Audit.IR.signal s (Audit.O11.Inst.bin g) x
```

## ITests

[Module](../MCSPAudit/ITests.lean) · 1 named theorems

### 1080 · [Audit.IR.on_tests](../MCSPAudit/ITests.lean#L12)

```lean
∀ {Ω Y tests inputs : List Audit.Bits} {ids : Audit.Row} {js : List Audit.Spec.Test.Column}
  {d R b B r s e t w H u F j M D M0 : Nat},
  Audit.Sampling.Plan ids inputs s R r b Y tests →
    Audit.Sampling.Draws Ω ids inputs js s (2 * B + 1) d →
      3 ≤ B →
        ids ≠ [] →
          ∀ (seeds : List Audit.O11.Coin),
            Audit.Sampling.testBound (List.length ids) inputs.length s R r * e <
                seeds.length →
              (∀ (x : Audit.Bits),
                  Audit.X7.supported ids x →
                    List.countP
                        (fun c => Audit.O11.runCoin c x != Audit.Sampling.mcsp ids inputs s x)
                        seeds ≤
                      e) →
                (∀ (c : Audit.O11.Coin), c ∈ seeds → Audit.O11.S c.snd ≤ M0) →
                  (∀ (c : Audit.O11.Coin),
                      c ∈ seeds →
                        (∀ (x : Audit.Bits),
                            x ∈ tests →
                              Audit.O11.runCoin c x = Audit.Sampling.mcsp ids inputs s x) →
                          ∃ C,
                            C.length ≤ M ∧
                              Audit.IR.Schedule (fun x => x ∈ tests) D C c.snd id []) →
                    2 ≤ R →
                      2 ≤ r →
                        2 * j ≤ r →
                          List.length ids < F ^ j →
                            1 ≤ F →
                              Audit.X7.Threshold (List.length ids) 0 b R B r F (t + w) H u
                                  (↑d) (Audit.Spec.mass js) →
                                Audit.IR.Budget D M w → 2 * List.length ids + t < M0
```

## ITie

[Module](../MCSPAudit/ITie.lean) · 3 named theorems

### 1081 · [Audit.IR.ties_cost](../MCSPAudit/ITie.lean#L19)

```lean
∀ (a : Nat) (f : Nat → Nat) (l : Audit.Row) (x y : Audit.Bits),
  List.length (Audit.IR.ties a f l x y) = List.length l ∧
    (Audit.Packing.pins (Audit.IR.ties a f l x y)).length = 2 * List.length l
```

### 1082 · [Audit.IR.tie_reply](../MCSPAudit/ITie.lean#L24)

```lean
∀ {U : Audit.IR.Domain} {t : Audit.IR.Tap} {s : Audit.Cut.Env} {h : List Audit.Packing.Signal}
  {q : Audit.O11.Query} {p : List Audit.O11.Inst},
  Audit.IR.Tracks U t (Audit.O11.Inst.ask q :: p) s h →
    ∀ (a : Nat) (f : Nat → Nat) (c : Bool) (d x y m : Audit.Bits),
      U x →
        U y →
          U m →
            s m = Audit.Packing.mix c d f (s x) (s y) →
              (∀ (g : Audit.Packing.Signal), g ∈ h → g m = g (Audit.IR.side a c d x y)) →
                Audit.Packing.solves c (Audit.IR.ties a f (t p) (s x) (s y)) d →
                  Audit.IR.signal s (Audit.O11.Inst.ask q) m =
                      Audit.IR.signal s (Audit.O11.Inst.ask q) (Audit.IR.side a c d x y) ∧
                    Audit.IR.advance s (Audit.O11.Inst.ask q) m =
                      Audit.Packing.mix c d (Audit.O11.upd (Audit.O11.Inst.ask q) f a)
                        (Audit.IR.advance s (Audit.O11.Inst.ask q) x)
                        (Audit.IR.advance s (Audit.O11.Inst.ask q) y)
```

### 1083 · [Audit.IR.dom_ask](../MCSPAudit/ITie.lean#L57)

```lean
∀ (q : Audit.O11.Query) (f : Nat → Nat) (a : Nat) {x y : Audit.Bits} {v : List Nat},
  a ∈ v →
    Audit.Packing.domain x y f v →
      Audit.Packing.domain (Audit.O11.tick (Audit.O11.Inst.ask q) x)
        (Audit.O11.tick (Audit.O11.Inst.ask q) y) (Audit.O11.upd (Audit.O11.Inst.ask q) f a) v
```

## IWide

[Module](../MCSPAudit/IWide.lean) · 2 named theorems

### 1084 · [Audit.IR.one_call](../MCSPAudit/IWide.lean#L14)

```lean
∀ {ids : Audit.Row} (ne : ids ≠ []) (inputs : List Audit.Bits) (s : Nat),
  have p := [Audit.O11.Inst.ask (Audit.IR.huge ne inputs s)];
  Audit.O11.S p = 0 ∧
    Audit.O11.queries p = 1 ∧
      Audit.O11.arity p = List.length ids ∧
        Audit.IR.AllRank (Audit.X7.supported ids) (List.length ids)
            [Audit.Sampling.mcsp ids inputs s] p id ∧
          ∀ (x : Audit.Bits),
            Audit.X7.supported ids x →
              Audit.O11.eval { src := 0, sign := false } p x =
                Audit.Sampling.mcsp ids inputs s x
```

### 1085 · [Audit.IR.all_pins](../MCSPAudit/IWide.lean#L39)

```lean
∀ {ids : Audit.Row} {inputs : List Audit.Bits} {s : Nat} {tests Y : List Audit.Bits}
  {R r b W : Nat},
  Audit.Sampling.Plan ids inputs s R r b Y tests →
    List.Nodup ids →
      2 ≤ r →
        Audit.IR.Narrow (fun x => x ∈ tests) W id (Audit.Sampling.mcsp ids inputs s) →
          List.length ids ≤ W
```

## IXor

[Module](../MCSPAudit/IXor.lean) · 4 named theorems

### 1086 · [Audit.IR.realizeRank](../MCSPAudit/IXor.lean#L7)

```lean
∀ (ids : Audit.Row),
  List.Nodup ids →
    ∀ (o : Audit.Program.Wire) (p : Audit.O11.Prog) (r : Nat) {U : Audit.IR.Domain}
      {tap : Audit.IR.Tap},
      Audit.IR.Tracks U tap p id [] →
        (∀ (d : Audit.Bits),
            Audit.X7.Short ids r d →
              ∃ x,
                U x ∧
                  U (Audit.Program.add x d) ∧
                    Audit.O11.eval o p (Audit.Program.add x d) ≠ Audit.O11.eval o p x) →
          ∃ fs,
            Audit.X7.Can (Audit.X7.Heavy ids) (Audit.X7.Base ids) (Audit.O11.X p) fs ∧
              (∀ (f : Audit.Packing.Signal), f ∈ fs → Audit.Spec.Test.Linear f) ∧
                List.length fs = 2 * Audit.O11.A p + Audit.IR.width tap p + 1 ∧
                  Audit.X7.Far ids r fs
```

### 1087 · [Audit.IR.xor_traffic](../MCSPAudit/IXor.lean#L38)

```lean
∀ {ids : Audit.Row} {r F j : Nat} (o : Audit.Program.Wire) (p : Audit.O11.Prog),
  List.Nodup ids →
    ∀ {U : Audit.IR.Domain} {tap : Audit.IR.Tap},
      Audit.IR.Tracks U tap p id [] →
        (∀ (d : Audit.Bits),
            Audit.X7.Short ids r d →
              ∃ x,
                U x ∧
                  U (Audit.Program.add x d) ∧
                    Audit.O11.eval o p (Audit.Program.add x d) ≠ Audit.O11.eval o p x) →
          2 ≤ r →
            2 * j ≤ r →
              List.length ids < F ^ j →
                1 ≤ F →
                  Audit.X7.Bound (List.length ids) (Audit.O11.X p)
                    (2 * Audit.O11.A p + Audit.IR.width tap p + 1) r F
```

### 1088 · [Audit.IR.more_ports](../MCSPAudit/IXor.lean#L49)

```lean
∀ {n s i j r f : Nat}, Audit.X7.Bound n s i r f → i ≤ j → Audit.X7.Bound n s j r f
```

### 1089 · [Audit.IR.xor_rank](../MCSPAudit/IXor.lean#L57)

```lean
∀ {ids : Audit.Row} {r F j W : Nat} {B : List Audit.Packing.Signal} (o : Audit.Program.Wire)
  (p : Audit.O11.Prog) {U : Audit.IR.Domain},
  Audit.IR.AllRank U W B p id →
    List.Nodup ids →
      (∀ (d : Audit.Bits),
          Audit.X7.Short ids r d →
            ∃ x,
              U x ∧
                U (Audit.Program.add x d) ∧
                  Audit.O11.eval o p (Audit.Program.add x d) ≠ Audit.O11.eval o p x) →
        2 ≤ r →
          2 * j ≤ r →
            List.length ids < F ^ j →
              1 ≤ F →
                Audit.X7.Bound (List.length ids) (Audit.O11.X p)
                    (2 * Audit.O11.A p + W * Audit.IR.countNew U p id [] + 1) r F ∧
                  Audit.X7.Bound (List.length ids) (Audit.O11.X p)
                    (2 * Audit.O11.A p + W * B.length + 1) r F
```
