# 14 · Repeated replies and the XOR budget

[Catalogue](README.md) · [Guide](../README.md) · [Start in ZRare](../MCSPAudit/ZRare.lean)

19 modules · 49 theorems · Draft 11+

Account for saved XOR gates without counting the same physical instruction twice.

The types below are pretty-printed from the imported Lean environment. Open a source line for local notation, definitions and the proof.

[ZBalance](#zbalance) · [ZDemand](#zdemand) · [ZDirect](#zdirect) · [ZExample](#zexample) · [ZFiber](#zfiber) · [ZFold](#zfold) · [ZGain](#zgain) · [ZMinimal](#zminimal) · [ZPorts](#zports) · [ZPromote](#zpromote) · [ZRandom](#zrandom) · [ZRank](#zrank) · [ZRankMin](#zrankmin) · [ZRare](#zrare) · [ZTests](#ztests) · [ZThin](#zthin) · [ZTight](#ztight) · [ZTrial](#ztrial) · [ZZero](#zzero)

## ZBalance

[Module](../MCSPAudit/ZBalance.lean) · 2 named theorems

### 1090 · [Audit.Comp.balance](../MCSPAudit/ZBalance.lean#L22)

```lean
∀ (t : Audit.IR.Tap) (o : Audit.Program.Wire) (p : Audit.O11.Prog) (k : Audit.Bits),
  Audit.Comp.hits t o p k =
      Audit.Comp.saveX p k + Audit.Comp.saveA p k + Audit.Comp.twice p k +
        Audit.Comp.freePorts t o p k ∧
    Audit.Comp.freePorts t o p k ≤ Audit.IR.width t p + 1 ∧
      Audit.Comp.twice p k ≤ Audit.Comp.saveX p k + Audit.Comp.saveA p k ∧
        Audit.Comp.twiceX p k ≤ Audit.Comp.twice p k ∧
          Audit.Comp.keepX p k + Audit.Comp.saveX p k = Audit.O11.X p
```

### 1091 · [Audit.Comp.compensated](../MCSPAudit/ZBalance.lean#L46)

```lean
∀ {U : Audit.IR.Domain} {t : Audit.IR.Tap} {W : Nat} {B : List Audit.Packing.Signal}
  {p : Audit.O11.Prog},
  Audit.IR.AllRank U W B p id →
    Audit.IR.Tracks U t p id [] →
      ∀ (o : Audit.Program.Wire) (w : Audit.Repair.Guesses),
        Audit.IR.fixedLeaves t o w p 0 0 id ≤
          W * Audit.IR.countNew U p id [] + 1 +
            2 *
              (Audit.Comp.saveX p Audit.Packing.zero + Audit.Comp.saveA p Audit.Packing.zero)
```

## ZDemand

[Module](../MCSPAudit/ZDemand.lean) · 4 named theorems

### 1092 · [Audit.Comp.read_count](../MCSPAudit/ZDemand.lean#L13)

```lean
∀ (t : Audit.IR.Tap) (o : Audit.Program.Wire) (w : Audit.Repair.Guesses) (p : Audit.O11.Prog)
  (i j : Nat) (s : Audit.Cut.Env) (k : Nat),
  Audit.Cut.uses k (Audit.IR.grove t o w p i j s) = List.count k (Audit.Comp.demandT t o p)
```

### 1093 · [Audit.Comp.count_write](../MCSPAudit/ZDemand.lean#L48)

```lean
∀ (l : Audit.Row) (j : Nat) (b : Bool) (k : Audit.Bits),
  List.countP (Audit.Program.write k j b) l =
    List.countP k (Audit.Packing.unusedBy j l) + List.count j l * b.toNat
```

### 1094 · [Audit.Comp.account](../MCSPAudit/ZDemand.lean#L59)

```lean
∀ (t : Audit.IR.Tap) (o : Audit.Program.Wire) (w : Audit.Repair.Guesses) (p : Audit.O11.Prog)
  (i j : Nat) (s : Audit.Cut.Env) (k : Audit.Bits),
  Audit.Comp.hits t o p k =
    Audit.IR.fixedLeaves t o w p i j s + List.countP k (Audit.Comp.demandT t o p)
```

### 1095 · [Audit.Comp.billed](../MCSPAudit/ZDemand.lean#L74)

```lean
∀ (t : Audit.IR.Tap) (o : Audit.Program.Wire) (w : Audit.Repair.Guesses) (p : Audit.O11.Prog),
  Audit.IR.fixedLeaves t o w p 0 0 id = Audit.Comp.hits t o p Audit.Packing.zero
```

## ZDirect

[Module](../MCSPAudit/ZDirect.lean) · 4 named theorems

### 1096 · [Audit.Comp.obstruction](../MCSPAudit/ZDirect.lean#L11)

```lean
∀ {N t v r F s k : Nat},
  Audit.Comp.Direct N t v r F →
    Audit.X7.Bound N s k r F → 8 * N + 4 * t + 9 * (v + 1) < 4 * s + 9 * k
```

### 1097 · [Audit.Comp.direct_gap](../MCSPAudit/ZDirect.lean#L27)

```lean
∀ {U : Audit.IR.Domain} {tap : Audit.IR.Tap} {p : Audit.O11.Prog} {o : Audit.Program.Wire}
  {ids : Audit.Row} {t r F j v : Nat},
  Audit.IR.Tracks U tap p id [] →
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
                Audit.IR.width tap p ≤ v →
                  Audit.Comp.Direct (List.length ids) t v r F →
                    4 * (2 * List.length ids + t) + Audit.Comp.refund tap o p +
                        9 * (v - Audit.IR.width tap p) <
                      4 * Audit.O11.S p + 14 * Audit.O11.A p
```

### 1098 · [Audit.Comp.reuse_gain](../MCSPAudit/ZDirect.lean#L39)

```lean
∀ {U : Audit.IR.Domain} {tap : Audit.IR.Tap} {p : Audit.O11.Prog} {o : Audit.Program.Wire}
  {ids : Audit.Row} {t r F j D : Nat} {B : List Audit.Packing.Signal},
  2 ≤ D →
    Audit.Comp.RankMin U D B o p →
      Audit.IR.Tracks U tap p id [] →
        List.Nodup ids →
          (∀ (x : Audit.Bits),
              Audit.X7.Short ids r x →
                ∃ y,
                  U y ∧
                    U (Audit.Program.add y x) ∧
                      Audit.O11.eval o p (Audit.Program.add y x) ≠ Audit.O11.eval o p y) →
            2 ≤ r →
              2 * j ≤ r →
                List.length ids < F ^ j →
                  1 ≤ F →
                    Audit.Comp.Direct (List.length ids) t (D * B.length) r F →
                      ∀ (w : Audit.Repair.Guesses),
                        14 * Audit.O11.A p ≤ 4 * Audit.IR.fixedLeaves tap o w p 0 0 id →
                          2 * List.length ids + t < Audit.O11.S p
```

### 1099 · [Audit.Comp.residual](../MCSPAudit/ZDirect.lean#L51)

```lean
∀ (tap : Audit.IR.Tap) (o : Audit.Program.Wire) (p : Audit.O11.Prog)
  (w : Audit.Repair.Guesses),
  have m := Audit.IR.fixedLeaves tap o w p 0 0 id;
  343 * m ≤ 16 * (22 * m) - Audit.Comp.refund tap o p ∧
    16 * (22 * m) - Audit.Comp.refund tap o p ≤ 350 * m
```

## ZExample

[Module](../MCSPAudit/ZExample.lean) · 2 named theorems

### 1100 · [Audit.Comp.example_32](../MCSPAudit/ZExample.lean#L11)

```lean
∀ {ids : Audit.Row} {inputs : List Audit.Bits} {e : Nat},
  Audit.Sampling.Addresses ids inputs →
    inputs.length = 32 →
      List.length ids = 2 ^ 32 →
        ∀ (seeds : List Audit.O11.Coin),
          (∀ (x : Audit.Bits),
              Audit.X7.supported ids x →
                List.countP
                    (fun c => Audit.O11.runCoin c x != Audit.Sampling.mcsp ids inputs 32 x)
                    seeds ≤
                  e) →
            2 ^ 4112 * e ≤ seeds.length →
              250 * List.countP (fun c => decide (Audit.Comp.Low ids (2 ^ 27) 0 c)) seeds ≤
                seeds.length
```

### 1101 · [Audit.Comp.dichotomy](../MCSPAudit/ZExample.lean#L27)

```lean
∀ {ids : Audit.Row} {tap : Audit.IR.Tap} {c : Audit.O11.Coin},
  Audit.IR.Tracks (Audit.X7.supported ids) tap c.snd id [] →
    ¬Audit.Comp.Low ids (2 ^ 27) 0 c →
      2 * List.length ids + 2 ^ 26 < Audit.O11.S c.snd ∨
        Audit.Comp.refund tap c.fst c.snd + 2 ^ 28 <
          14 * Audit.O11.A c.snd + 9 * Audit.IR.width tap c.snd
```

## ZFiber

[Module](../MCSPAudit/ZFiber.lean) · 4 named theorems

### 1102 · [Audit.Comp.prefix_eq](../MCSPAudit/ZFiber.lean#L6)

```lean
∀ (l : Audit.Row) (x y : Audit.Bits) (u v : List Bool),
  List.map x l ++ u = List.map y l ++ v ↔ (∀ (i : Nat), i ∈ l → x i = y i) ∧ u = v
```

### 1103 · [Audit.Comp.fiber_aux](../MCSPAudit/ZFiber.lean#L12)

```lean
∀ {U : Audit.IR.Domain} {t : Audit.IR.Tap} {p : Audit.O11.Prog} {s : Audit.Cut.Env}
  {h : List Audit.Packing.Signal},
  Audit.IR.Tracks U t p s h →
    ∀ (o : Audit.Program.Wire) (k x y : Audit.Bits),
      U x →
        U y →
          (∀ (f : Audit.Packing.Signal), f ∈ h → f x = f y) →
            Audit.Comp.agree k (s x) (s y) →
              (Audit.Comp.runF o (Audit.Comp.frozen t p k (s x)) (s y) =
                  Audit.Comp.actual t o p (s x) ↔
                Audit.Comp.actual t o p (s y) = Audit.Comp.actual t o p (s x))
```

### 1104 · [Audit.Comp.actual_ok](../MCSPAudit/ZFiber.lean#L47)

```lean
∀ (t : Audit.IR.Tap) (o : Audit.Program.Wire) (p : Audit.O11.Prog) (x y : Audit.Bits),
  (Audit.Comp.actual t o p x).length = Audit.IR.width t p + 1 ∧
    (Audit.Comp.actual t o p y = Audit.Comp.actual t o p x →
      Audit.O11.eval o p y = Audit.O11.eval o p x)
```

### 1105 · [Audit.Comp.specialize](../MCSPAudit/ZFiber.lean#L60)

```lean
∀ {U : Audit.IR.Domain} {t : Audit.IR.Tap} {p : Audit.O11.Prog},
  Audit.IR.Tracks U t p id [] →
    ∀ (o : Audit.Program.Wire) (w : Audit.Repair.Guesses) (x : Audit.Bits),
      U x →
        have f := Audit.Comp.frozen t p Audit.Packing.zero x;
        Audit.Comp.costF f + Audit.Comp.saveX p Audit.Packing.zero +
              Audit.Comp.saveA p Audit.Packing.zero =
            Audit.O11.S p ∧
          Audit.IR.fixedLeaves t o w p 0 0 id + 2 * Audit.Comp.costF f ≤
              2 * Audit.O11.S p + Audit.IR.width t p + 1 ∧
            (Audit.Comp.runF o f x).length = Audit.IR.width t p + 1 ∧
              ∀ (y : Audit.Bits),
                U y →
                  (Audit.Comp.runF o f y = Audit.Comp.runF o f x ↔
                      Audit.Comp.actual t o p y = Audit.Comp.actual t o p x) ∧
                    (Audit.Comp.runF o f y = Audit.Comp.runF o f x →
                      Audit.O11.eval o p y = Audit.O11.eval o p x)
```

## ZFold

[Module](../MCSPAudit/ZFold.lean) · 4 named theorems

### 1106 · [Audit.Comp.unary_free](../MCSPAudit/ZFold.lean#L23)

```lean
∀ (f : Bool → Bool), (∃ b, ∀ (x : Bool), f x = b) ∨ ∃ b, ∀ (x : Bool), f x = (x ^^ b)
```

### 1107 · [Audit.Comp.size](../MCSPAudit/ZFold.lean#L39)

```lean
∀ (t : Audit.IR.Tap) (p : Audit.O11.Prog) (k x : Audit.Bits),
  Audit.Comp.costF (Audit.Comp.frozen t p k x) + Audit.Comp.saveX p k + Audit.Comp.saveA p k =
    Audit.O11.S p
```

### 1108 · [Audit.Comp.bin_agree](../MCSPAudit/ZFold.lean#L57)

```lean
∀ (o : Audit.Program.Wire) (g : Audit.Program.Op) (p : List Audit.Comp.Step)
  {k x y : Audit.Bits},
  Audit.Comp.agree k x y →
    Audit.Comp.runF o (Audit.Comp.foldGate g k x :: p) y =
        Audit.Comp.runF o p (Audit.Program.step g y) ∧
      Audit.Comp.agree (Audit.Comp.updateK k (Audit.O11.Inst.bin g)) (Audit.Program.step g x)
        (Audit.Program.step g y)
```

### 1109 · [Audit.Comp.anchor](../MCSPAudit/ZFold.lean#L77)

```lean
∀ (t : Audit.IR.Tap) (o : Audit.Program.Wire) (p : Audit.O11.Prog) (k x : Audit.Bits),
  Audit.Comp.runF o (Audit.Comp.frozen t p k x) x = Audit.Comp.actual t o p x
```

## ZGain

[Module](../MCSPAudit/ZGain.lean) · 1 named theorems

### 1110 · [Audit.Comp.gain](../MCSPAudit/ZGain.lean#L12)

```lean
∀ {Ω A : List Audit.Bits} {ids P : Audit.Row} {js : List Audit.Spec.Test.Column} {D : Int}
  {o : Audit.Program.Wire} {p : Audit.O11.Prog} {R b B r F j t h u : Nat}
  {U : Audit.IR.Domain} {tap : Audit.IR.Tap},
  Audit.IR.Tracks U tap p id [] →
    Audit.O11.Good Ω A o p ids P R b →
      Audit.Spec.Test.Data Ω ids js D →
        ids ≠ [] →
          3 ≤ B →
            Audit.Spec.projects Ω ids (2 * B + 1) →
              2 ≤ R →
                (∀ (w : Audit.Repair.Guesses),
                    (∀ (i : Nat), (w i).src ∈ ids) →
                      List.flatMap Audit.Repair.addresses (Audit.O11.prepared11 o p w B) ⊆
                        ids) →
                  (∀ (v : Audit.Bits),
                      Audit.X7.Short ids r v →
                        ∃ x,
                          U x ∧
                            U (Audit.Program.add x v) ∧
                              Audit.O11.eval o p (Audit.Program.add x v) ≠
                                Audit.O11.eval o p x) →
                    2 ≤ r →
                      2 * j ≤ r →
                        List.length ids < F ^ j →
                          1 ≤ F →
                            Audit.Comp.Trial (List.length ids) (List.length P) b R B r F t h u
                                (Audit.O11.arity p) (Audit.O11.queries p)
                                (Audit.IR.width tap p) (Audit.Comp.refund tap o p) D
                                (Audit.Spec.mass js) →
                              2 * List.length ids + t < Audit.O11.S p
```

## ZMinimal

[Module](../MCSPAudit/ZMinimal.lean) · 3 named theorems

### 1111 · [Audit.Comp.count_le](../MCSPAudit/ZMinimal.lean#L7)

```lean
∀ {U : Audit.IR.Domain} {p : Audit.O11.Prog} {s : Audit.Cut.Env}
  {h : List Audit.Packing.Signal} {k : Audit.Bits} {l : List Audit.Packing.Signal}
  (full : Bool),
  Audit.Comp.Stored s k h →
    h ⊆ l → Audit.IR.countNew U (Audit.Comp.promote full p k) s l ≤ Audit.IR.countNew U p s h
```

### 1112 · [Audit.Comp.no_double](../MCSPAudit/ZMinimal.lean#L52)

```lean
∀ {U : Audit.IR.Domain} {D : Nat} {o : Audit.Program.Wire} {p : Audit.O11.Prog},
  2 ≤ D → Audit.Comp.Minimal U D o p → Audit.Comp.twice p Audit.Packing.zero = 0
```

### 1113 · [Audit.Comp.minimal_fiber](../MCSPAudit/ZMinimal.lean#L61)

```lean
∀ {U : Audit.IR.Domain} {D : Nat} {o : Audit.Program.Wire} {p : Audit.O11.Prog}
  {t : Audit.IR.Tap},
  2 ≤ D →
    Audit.Comp.Minimal U D o p →
      Audit.IR.Tracks U t p id [] →
        ∀ (x : Audit.Bits) (w : Audit.Repair.Guesses),
          Audit.IR.fixedLeaves t o w p 0 0 id +
                Audit.Comp.costF (Audit.Comp.frozen t p Audit.Packing.zero x) =
              Audit.O11.S p + Audit.Comp.freePorts t o p Audit.Packing.zero ∧
            Audit.IR.fixedLeaves t o w p 0 0 id +
                Audit.Comp.costF (Audit.Comp.frozen t p Audit.Packing.zero x) ≤
              Audit.O11.S p + Audit.IR.width t p + 1
```

## ZPorts

[Module](../MCSPAudit/ZPorts.lean) · 3 named theorems

### 1114 · [Audit.Comp.compact_len](../MCSPAudit/ZPorts.lean#L23)

```lean
∀ (t : Audit.IR.Tap) (o : Audit.Program.Wire) (p : Audit.O11.Prog) (k d : Audit.Bits),
  (Audit.Comp.compact t o p k d).length = Audit.Comp.portsKept t o p k
```

### 1115 · [Audit.Comp.ret_len](../MCSPAudit/ZPorts.lean#L27)

```lean
∀ (k : Audit.Bits) (l : Audit.Row),
  (Audit.Comp.retain k l).length + List.countP k l = List.length l
```

### 1116 · [Audit.Comp.exact_ports](../MCSPAudit/ZPorts.lean#L36)

```lean
∀ (t : Audit.IR.Tap) (o : Audit.Program.Wire) (p : Audit.O11.Prog) (k : Audit.Bits),
  Audit.Comp.portsKept t o p k + Audit.Comp.hits t o p k =
    2 * Audit.O11.A p + Audit.IR.width t p + 1 + Audit.Comp.saveX p k + Audit.Comp.twiceX p k
```

## ZPromote

[Module](../MCSPAudit/ZPromote.lean) · 3 named theorems

### 1117 · [Audit.Comp.promotion](../MCSPAudit/ZPromote.lean#L29)

```lean
∀ (full : Bool) (o : Audit.Program.Wire) (p : Audit.O11.Prog) (k x : Audit.Bits),
  Audit.O11.eval o (Audit.Comp.promote full p k) x = Audit.O11.eval o p x ∧
    Audit.O11.S (Audit.Comp.promote full p k) +
        Audit.Comp.chargeG (Audit.Comp.move full) p k =
      Audit.O11.S p
```

### 1118 · [Audit.Comp.promote_width](../MCSPAudit/ZPromote.lean#L44)

```lean
∀ {D : Nat} {p : Audit.O11.Prog},
  2 ≤ D →
    Audit.Comp.WidthOK D p →
      ∀ (full : Bool) (k : Audit.Bits), Audit.Comp.WidthOK D (Audit.Comp.promote full p k)
```

### 1119 · [Audit.Comp.stored_next](../MCSPAudit/ZPromote.lean#L60)

```lean
∀ {s : Audit.Cut.Env} {k : Audit.Bits} {h : List Audit.Packing.Signal},
  Audit.Comp.Stored s k h →
    ∀ (g : Audit.O11.Inst),
      Audit.Comp.Stored (Audit.IR.advance s g) (Audit.Comp.updateK k g)
        (match g with
        | Audit.O11.Inst.bin g => h
        | Audit.O11.Inst.ask q => Audit.IR.signal s g :: h)
```

## ZRandom

[Module](../MCSPAudit/ZRandom.lean) · 2 named theorems

### 1120 · [Audit.Comp.witness_seed](../MCSPAudit/ZRandom.lean#L10)

```lean
∀ {ids : Audit.Row} {inputs : List Audit.Bits} {b s r e : Nat},
  Audit.Sampling.Addresses ids inputs →
    Audit.Sampling.countBound inputs.length s < 2 ^ (b + 1) →
      b * r < List.length ids →
        ∀ (seeds : List Audit.O11.Coin),
          2 * Audit.Sampling.volume (List.length ids) r * e < seeds.length →
            (∀ (x : Audit.Bits),
                Audit.X7.supported ids x →
                  List.countP
                      (fun c => Audit.O11.runCoin c x != Audit.Sampling.mcsp ids inputs s x)
                      seeds ≤
                    e) →
              ∃ c,
                c ∈ seeds ∧
                  ∀ (d : Audit.Bits),
                    Audit.X7.Short ids r d →
                      ∃ x,
                        Audit.X7.supported ids x ∧
                          Audit.X7.supported ids (Audit.Program.add x d) ∧
                            Audit.O11.runCoin c (Audit.Program.add x d) ≠
                              Audit.O11.runCoin c x
```

### 1121 · [Audit.Comp.mcsp_gap](../MCSPAudit/ZRandom.lean#L36)

```lean
∀ {ids : Audit.Row} {inputs : List Audit.Bits} {b s r e j F t v M : Nat},
  Audit.Sampling.Addresses ids inputs →
    Audit.Sampling.countBound inputs.length s < 2 ^ (b + 1) →
      b * r < List.length ids →
        ∀ (seeds : List Audit.O11.Coin),
          2 * Audit.Sampling.volume (List.length ids) r * e < seeds.length →
            (∀ (x : Audit.Bits),
                Audit.X7.supported ids x →
                  List.countP
                      (fun c => Audit.O11.runCoin c x != Audit.Sampling.mcsp ids inputs s x)
                      seeds ≤
                    e) →
              (∀ (c : Audit.O11.Coin), c ∈ seeds → Audit.O11.S c.snd ≤ M) →
                (∀ (c : Audit.O11.Coin),
                    c ∈ seeds →
                      ∃ tap,
                        Audit.IR.Tracks (Audit.X7.supported ids) tap c.snd id [] ∧
                          Audit.IR.width tap c.snd ≤ v ∧
                            14 * Audit.O11.A c.snd ≤
                              Audit.Comp.refund tap c.fst c.snd +
                                9 * (v - Audit.IR.width tap c.snd)) →
                  2 ≤ r →
                    2 * j ≤ r →
                      List.length ids < F ^ j →
                        1 ≤ F →
                          Audit.Comp.Direct (List.length ids) t v r F →
                            2 * List.length ids + t < M
```

## ZRank

[Module](../MCSPAudit/ZRank.lean) · 4 named theorems

### 1122 · [Audit.Comp.cube_list](../MCSPAudit/ZRank.lean#L6)

```lean
∀ {u : Audit.Packing.Signal} {B : List Audit.Packing.Signal},
  u ∈ Audit.IR.cube B → ∃ l, l.Sublist B ∧ Audit.IR.parityOf l = u
```

### 1123 · [Audit.Comp.xor_span](../MCSPAudit/ZRank.lean#L23)

```lean
∀ {U : Audit.IR.Domain} {B : List Audit.Packing.Signal} {k : Audit.Bits} {s : Audit.Cut.Env},
  Audit.Comp.InSpan U B k s →
    ∀ (g : Audit.Program.Op),
      Audit.Comp.move false k g = true →
        Audit.IR.Span U B (Audit.IR.signal s (Audit.O11.Inst.bin g))
```

### 1124 · [Audit.Comp.span_next](../MCSPAudit/ZRank.lean#L36)

```lean
∀ {U : Audit.IR.Domain} {B : List Audit.Packing.Signal} {k : Audit.Bits} {s : Audit.Cut.Env}
  {g : Audit.O11.Inst},
  Audit.Comp.InSpan U B k s →
    (match g with
      | Audit.O11.Inst.bin g => True
      | Audit.O11.Inst.ask q => Audit.IR.Span U B (Audit.IR.signal s g)) →
      Audit.Comp.InSpan U B (Audit.Comp.updateK k g) (Audit.IR.advance s g)
```

### 1125 · [Audit.Comp.rank_safe](../MCSPAudit/ZRank.lean#L53)

```lean
∀ {U : Audit.IR.Domain} {D : Nat} {B : List Audit.Packing.Signal} {p : Audit.O11.Prog}
  {s : Audit.Cut.Env} {k : Audit.Bits},
  2 ≤ D →
    Audit.IR.AllRank U D B p s →
      Audit.Comp.InSpan U B k s → Audit.IR.AllRank U D B (Audit.Comp.promote false p k) s
```

## ZRankMin

[Module](../MCSPAudit/ZRankMin.lean) · 1 named theorems

### 1126 · [Audit.Comp.no_double_x](../MCSPAudit/ZRankMin.lean#L14)

```lean
∀ {U : Audit.IR.Domain} {D : Nat} {B : List Audit.Packing.Signal} {o : Audit.Program.Wire}
  {p : Audit.O11.Prog},
  2 ≤ D → Audit.Comp.RankMin U D B o p → Audit.Comp.twiceX p Audit.Packing.zero = 0
```

## ZRare

[Module](../MCSPAudit/ZRare.lean) · 2 named theorems

### 1127 · [Audit.Comp.net_gap](../MCSPAudit/ZRare.lean#L9)

```lean
∀ {U : Audit.IR.Domain} {tap : Audit.IR.Tap} {p : Audit.O11.Prog} {o : Audit.Program.Wire}
  {ids : Audit.Row} {r j G t V : Nat},
  Audit.IR.Tracks U tap p id [] →
    List.Nodup ids →
      (∀ (d : Audit.Bits),
          Audit.X7.Short ids r d →
            ∃ x,
              U x ∧
                U (Audit.Program.add x d) ∧
                  Audit.O11.eval o p (Audit.Program.add x d) ≠ Audit.O11.eval o p x) →
        2 ≤ r →
          2 * j ≤ r →
            List.length ids < G ^ j →
              1 ≤ G →
                Audit.Comp.Direct (List.length ids) t V r G →
                  4 * (2 * List.length ids + t) + Audit.Comp.refund tap o p + 9 * V <
                    4 * Audit.O11.S p + 14 * Audit.O11.A p + 9 * Audit.IR.width tap p
```

### 1128 · [Audit.Comp.rare](../MCSPAudit/ZRare.lean#L29)

```lean
∀ {ids : Audit.Row} {inputs : List Audit.Bits} {b s r e j G t V : Nat},
  Audit.Sampling.Addresses ids inputs →
    Audit.Sampling.countBound inputs.length s < 2 ^ (b + 1) →
      b * r < List.length ids →
        ∀ (seeds : List Audit.O11.Coin),
          (∀ (x : Audit.Bits),
              Audit.X7.supported ids x →
                List.countP
                    (fun c => Audit.O11.runCoin c x != Audit.Sampling.mcsp ids inputs s x)
                    seeds ≤
                  e) →
            2 ≤ r →
              2 * j ≤ r →
                List.length ids < G ^ j →
                  1 ≤ G →
                    Audit.Comp.Direct (List.length ids) t V r G →
                      List.countP (fun c => decide (Audit.Comp.Low ids t V c)) seeds ≤
                        2 * Audit.Sampling.volume (List.length ids) r * e
```

## ZTests

[Module](../MCSPAudit/ZTests.lean) · 1 named theorems

### 1129 · [Audit.Comp.on_tests](../MCSPAudit/ZTests.lean#L9)

```lean
∀ {Ω Y tests inputs : List Audit.Bits} {ids : Audit.Row} {js : List Audit.Spec.Test.Column}
  {d R b B r s e t H u F j M0 : Nat},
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
                      c ∈ seeds → Audit.O11.usesIn c.fst (Audit.O11.trimmed c) ⊆ ids) →
                    (∀ (c : Audit.O11.Coin),
                        c ∈ seeds →
                          (∀ (x : Audit.Bits),
                              x ∈ tests →
                                Audit.O11.runCoin c x = Audit.Sampling.mcsp ids inputs s x) →
                            ∃ tap,
                              Audit.IR.Tracks (fun x => x ∈ tests) tap (Audit.O11.trimmed c)
                                  id [] ∧
                                Audit.Comp.Trial (List.length ids) 0 b R B r F t H u
                                  (Audit.O11.arity (Audit.O11.trimmed c))
                                  (Audit.O11.queries (Audit.O11.trimmed c))
                                  (Audit.IR.width tap (Audit.O11.trimmed c))
                                  (Audit.Comp.refund tap c.fst (Audit.O11.trimmed c)) (↑d)
                                  (Audit.Spec.mass js)) →
                      2 ≤ R →
                        2 ≤ r →
                          2 * j ≤ r →
                            List.length ids < F ^ j → 1 ≤ F → 2 * List.length ids + t < M0
```

## ZThin

[Module](../MCSPAudit/ZThin.lean) · 1 named theorems

### 1130 · [Audit.Comp.compileThin](../MCSPAudit/ZThin.lean#L6)

```lean
∀ (tap : Audit.IR.Tap) (ids : Audit.Row),
  List.Nodup ids →
    ∀ (o : Audit.Program.Wire) (p : Audit.O11.Prog) (pool : Audit.Packing.Signal → Prop),
      (∀ (f : Audit.Packing.Signal), Audit.X7.Base ids f → pool f) →
        (∀ (f : Audit.Packing.Signal), pool f → Audit.X7.Valid ids f) →
          ∀ (s : Nat → Audit.Packing.Signal),
            (∀ (i : Nat), pool (s i)) →
              ∀ (k : Audit.Bits),
                Audit.Comp.Marked k s →
                  ∀ (out : Audit.X7.Forms),
                    (∀ (f : Audit.Packing.Signal), f ∈ out → pool f) →
                      ∃ fs,
                        Audit.X7.Can (Audit.X7.Heavy ids) pool (Audit.Comp.keepX p k) fs ∧
                          (∀ (f : Audit.Packing.Signal), f ∈ fs → Audit.Spec.Test.Linear f) ∧
                            ∀ (x : Audit.Bits),
                              List.map (fun f => f x) fs =
                                List.map (fun f => f x) out ++
                                  Audit.Comp.compact tap o p k fun i => s i x
```

## ZTight

[Module](../MCSPAudit/ZTight.lean) · 3 named theorems

### 1131 · [Audit.Comp.realizeT](../MCSPAudit/ZTight.lean#L7)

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
            Audit.X7.Can (Audit.X7.Heavy ids) (Audit.X7.Base ids)
                (Audit.Comp.keepX p Audit.Packing.zero) fs ∧
              (∀ (f : Audit.Packing.Signal), f ∈ fs → Audit.Spec.Test.Linear f) ∧
                List.length fs = Audit.Comp.portsKept tap o p Audit.Packing.zero ∧
                  Audit.X7.Far ids r fs
```

### 1132 · [Audit.Comp.xor_tight](../MCSPAudit/ZTight.lean#L38)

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
                  Audit.X7.Bound (List.length ids) (Audit.Comp.keepX p Audit.Packing.zero)
                    (Audit.Comp.portsKept tap o p Audit.Packing.zero) r F
```

### 1133 · [Audit.Comp.price](../MCSPAudit/ZTight.lean#L50)

```lean
∀ (tap : Audit.IR.Tap) (o : Audit.Program.Wire) (w : Audit.Repair.Guesses)
  (p : Audit.O11.Prog),
  have old := 4 * Audit.O11.X p + 9 * (2 * Audit.O11.A p + Audit.IR.width tap p + 1);
  have new :=
    4 * Audit.Comp.keepX p Audit.Packing.zero +
      9 * Audit.Comp.portsKept tap o p Audit.Packing.zero;
  have m := Audit.IR.fixedLeaves tap o w p 0 0 id;
  new + 2 * m ≤ old ∧
    (Audit.Comp.twiceX p Audit.Packing.zero = 0 → new + 4 * m ≤ old) ∧
      new + 9 * m =
        old + 5 * Audit.Comp.saveX p Audit.Packing.zero +
          9 * Audit.Comp.twiceX p Audit.Packing.zero
```

## ZTrial

[Module](../MCSPAudit/ZTrial.lean) · 2 named theorems

### 1134 · [Audit.Comp.pool_cost](../MCSPAudit/ZTrial.lean#L12)

```lean
∀ {N S a s r F t k credit s₁ k₁ : Nat} {D C : Int},
  0 < D →
    Audit.X7.Bound N s₁ k₁ r F →
      4 * s₁ + 9 * k₁ + credit ≤ 4 * s + 9 * (2 * a + k + 1) →
        s + a = S →
          D * (7 * ↑a + 16 * ↑N) ≤ 8 * (D * ↑S + C) →
            S ≤ 2 * N + t →
              4 * D * (↑r + 1) * ↑N ≤
                (5 + 4 * ↑F) *
                  ((↑r + 1) * (D * (20 * ↑t + 9 + 9 * ↑k - ↑credit) + 16 * C) + 8 * D * ↑N)
```

### 1135 · [Audit.Comp.payment](../MCSPAudit/ZTrial.lean#L42)

```lean
∀ (tap : Audit.IR.Tap) (o : Audit.Program.Wire) (p : Audit.O11.Prog)
  (w : Audit.Repair.Guesses),
  have m := Audit.IR.fixedLeaves tap o w p 0 0 id;
  2 * m ≤ Audit.Comp.refund tap o p ∧
    (Audit.Comp.twiceX p Audit.Packing.zero = 0 → 4 * m ≤ Audit.Comp.refund tap o p) ∧
      Audit.Comp.refund tap o p + 5 * Audit.Comp.saveX p Audit.Packing.zero +
          9 * Audit.Comp.twiceX p Audit.Packing.zero =
        9 * m
```

## ZZero

[Module](../MCSPAudit/ZZero.lean) · 3 named theorems

### 1136 · [Audit.Comp.next_mark](../MCSPAudit/ZZero.lean#L10)

```lean
∀ {k : Audit.Bits} {s : Nat → Audit.Packing.Signal},
  Audit.Comp.Marked k s →
    ∀ (g : Audit.O11.Inst) (c : Audit.Packing.Signal),
      (Audit.Comp.updateK k g g.dst = true → c = Audit.X7.blank) →
        Audit.Comp.Marked (Audit.Comp.updateK k g) fun i => if i = g.dst then c else s i
```

### 1137 · [Audit.Comp.zeros](../MCSPAudit/ZZero.lean#L21)

```lean
∀ {k d : Audit.Bits},
  Audit.Comp.Masked k d →
    ∀ (l : Audit.Row),
      (∀ (b : Bool), b ∈ List.map d (Audit.Comp.retain k l) → b = false) →
        ∀ (b : Bool), b ∈ List.map d l → b = false
```

### 1138 · [Audit.Comp.recover_scan](../MCSPAudit/ZZero.lean#L29)

```lean
∀ (t : Audit.IR.Tap) (o : Audit.Program.Wire) (p : Audit.O11.Prog) {k d : Audit.Bits},
  Audit.Comp.Masked k d →
    (∀ (b : Bool), b ∈ Audit.Comp.compact t o p k d → b = false) →
      ∀ (b : Bool), b ∈ Audit.IR.scan t o p d → b = false
```
