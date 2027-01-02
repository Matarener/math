# 02 · Packing and the first coupling

[Catalogue](README.md) · [Guide](../README.md) · [Start in Section3](../MCSPAudit/Section3.lean)

13 modules · 82 theorems · Draft 3-4

Pack disjoint moves at both endpoints and bound the average loss over the sample.

The types below are pretty-printed from the imported Lean environment. Open a source line for local notation, definitions and the proof.

[Exact](#exact) · [Masks](#masks) · [MeanLoss](#meanloss) · [NormalizePair](#normalizepair) · [Packing](#packing) · [PackingTests](#packingtests) · [PairBound](#pairbound) · [PairModel](#pairmodel) · [Section3](#section3) · [Selection](#selection) · [SourceLoss](#sourceloss) · [Superpose](#superpose) · [WireIdentity](#wireidentity)

## Exact

[Module](../MCSPAudit/Exact.lean) · 3 named theorems

### 0182 · [Audit.Packing.pin_split](../MCSPAudit/Exact.lean#L13)

```lean
∀ (l r t : Bool),
  (l = false → r = false → t = false) →
    l.toNat + r.toNat =
      t.toNat + ((l ^^ r) && !t).toNat + (l && r && t).toNat + 2 * (l && r && !t).toNat
```

### 0183 · [Audit.Packing.incidence_split](../MCSPAudit/Exact.lean#L18)

```lean
∀ (p : List Audit.Program.Op) (x y : Audit.Bits),
  Audit.Packing.incidence p x y =
    Audit.Packing.changes p x y + Audit.Repair.L p x y + Audit.Packing.two false p x y +
      2 * Audit.Packing.two true p x y
```

### 0184 · [Audit.Packing.packing_lemma](../MCSPAudit/Exact.lean#L33)

```lean
∀ (o : Audit.Program.Wire) (p : List Audit.Program.Op) (x y : Audit.Bits) (ids : List Nat),
  ids.Nodup →
    (∀ (i : Nat), x i ≠ y i → i ∈ ids) →
      Audit.Program.run o p y = Audit.Program.run o p x →
        ∃ rs xs ys,
          Audit.Packing.PairMoves o p x y ids rs xs ys ∧
            2 * Audit.Packing.dist ids x y ≤
                Audit.Packing.two false p x y + 2 * Audit.Packing.two true p x y + xs.length +
                  ys.length ∧
              Audit.Packing.traceSep p x
                  (List.map (fun d => Audit.Packing.mix false d id x y) xs) ∧
                Audit.Packing.traceSep p y
                  (List.map (fun d => Audit.Packing.mix true d id x y) ys)
```

## Masks

[Module](../MCSPAudit/Masks.lean) · 10 named theorems

### 0185 · [Audit.Packing.Pack.sub](../MCSPAudit/Masks.lean#L31)

```lean
∀ {v : List Nat} {rs : Audit.Packing.Rules} {c : Bool} {xs ys : List Audit.Bits},
  Audit.Packing.Pack v rs c xs → ys.Sublist xs → Audit.Packing.Pack v rs c ys
```

### 0186 · [Audit.Packing.neutral](../MCSPAudit/Masks.lean#L38)

```lean
∀ (c : Bool) (r : Audit.Packing.Rule), Audit.Packing.Rule.ok c Audit.Packing.zero r
```

### 0187 · [Audit.Packing.locality](../MCSPAudit/Masks.lean#L41)

```lean
∀ (c : Bool) (d e : Audit.Bits) (r : Audit.Packing.Rule),
  (∀ (i : Nat), i ∈ r.pins → d i = e i) →
    Audit.Packing.Rule.ok c d r → Audit.Packing.Rule.ok c e r
```

### 0188 · [Audit.Packing.absent](../MCSPAudit/Masks.lean#L50)

```lean
∀ (c : Bool) (i : Nat) (rs : Audit.Packing.Rules),
  ¬i ∈ Audit.Packing.pins rs → Audit.Packing.solves c rs (Audit.Packing.unitMask i)
```

### 0189 · [Audit.Packing.counting](../MCSPAudit/Masks.lean#L58)

```lean
∀ {α : Type} (xs : List α) (f g : α → Bool),
  (∀ (d : α), d ∈ xs → f d = true → g d = true) → List.countP f xs ≤ List.countP g xs
```

### 0190 · [Audit.Packing.count_or](../MCSPAudit/Masks.lean#L62)

```lean
∀ {α : Type} (xs : List α) (f g : α → Bool),
  List.countP (fun d => f d || g d) xs ≤ List.countP f xs + List.countP g xs
```

### 0191 · [Audit.Packing.occ](../MCSPAudit/Masks.lean#L70)

```lean
∀ (xs : List Nat), xs.Nodup → ∀ (i : Nat), List.countP (fun j => j == i) xs ≤ 1
```

### 0192 · [Audit.Packing.count_sum](../MCSPAudit/Masks.lean#L82)

```lean
∀ (v ps : List Nat), v.Nodup → (List.map (fun i => List.count i ps) v).sum ≤ ps.length
```

### 0193 · [Audit.Packing.clip](../MCSPAudit/Masks.lean#L101)

```lean
∀ (xs : List Audit.Bits) (f : Audit.Bits → Bool),
  ∃ ys, ys.Sublist xs ∧ List.countP f ys ≤ 1 ∧ xs.length ≤ ys.length + (List.countP f xs - 1)
```

### 0194 · [Audit.Packing.extend_pack](../MCSPAudit/Masks.lean#L124)

```lean
∀ {i : Nat} {r : Audit.Packing.Rule} {rs : Audit.Packing.Rules} {v : List Nat}
  (ext : Audit.Packing.Extension i r),
  ¬i ∈ Audit.Packing.pins rs →
    ∀ (c : Bool) {xs : List Audit.Bits},
      Audit.Packing.Pack (v.erase i) rs c xs →
        v.Nodup →
          ∃ ys,
            Audit.Packing.Pack v (r :: rs) c ys ∧
              xs.length ≤ ys.length + (List.countP (ext.val c) xs - 1)
```

## MeanLoss

[Module](../MCSPAudit/MeanLoss.lean) · 10 named theorems

### 0195 · [Audit.Packing.balanced_of_rich](../MCSPAudit/MeanLoss.lean#L8)

```lean
∀ (Ω : List Audit.Bits) (ids : List Nat),
  Audit.Guards.Uniform Ω →
    (∀ (i : Nat), i ∈ ids → ∃ x, x ∈ Ω ∧ ∃ y, y ∈ Ω ∧ x i ≠ y i) →
      Audit.Packing.Balanced Ω ids
```

### 0196 · [Audit.Packing.two_counts](../MCSPAudit/MeanLoss.lean#L20)

```lean
∀ (Ω : List Audit.Bits) (f : Audit.Packing.Signal),
  List.countP f Ω + List.countP (fun x => !f x) Ω = Ω.length
```

### 0197 · [Audit.Packing.one_signal](../MCSPAudit/MeanLoss.lean#L25)

```lean
∀ (Ω : List Audit.Bits) (f : Audit.Packing.Signal),
  (2 * Audit.Guards.pairSum Ω fun x y => Audit.Packing.diff (f x) (f y)) ≤
      Ω.length * Ω.length ∧
    (2 * List.countP f Ω = Ω.length →
      (2 * Audit.Guards.pairSum Ω fun x y => Audit.Packing.diff (f x) (f y)) =
        Ω.length * Ω.length)
```

### 0198 · [Audit.Packing.all_signals](../MCSPAudit/MeanLoss.lean#L45)

```lean
∀ (Ω : List Audit.Bits) (fs : List Audit.Packing.Signal),
  2 * Audit.Guards.pairSum Ω (Audit.Packing.weighted fs) ≤ Ω.length * Ω.length * fs.length
```

### 0199 · [Audit.Packing.input_mean](../MCSPAudit/MeanLoss.lean#L57)

```lean
∀ (Ω : List Audit.Bits) (ids : List Nat),
  Audit.Packing.Balanced Ω ids →
    2 * Audit.Guards.pairSum Ω (Audit.Packing.dist ids) = Ω.length * Ω.length * ids.length
```

### 0200 · [Audit.Packing.total_on](../MCSPAudit/MeanLoss.lean#L70)

```lean
∀ (Ω : List Audit.Bits) (f g : Audit.Bits → Nat) (k : Nat),
  (∀ (x : Audit.Bits), x ∈ Ω → f x ≤ g x + k) →
    Audit.total Ω f ≤ Audit.total Ω g + Ω.length * k
```

### 0201 · [Audit.Packing.pairs_on](../MCSPAudit/MeanLoss.lean#L80)

```lean
∀ (Ω : List Audit.Bits) (f g : Audit.Bits → Audit.Bits → Nat) (k : Nat),
  (∀ (x : Audit.Bits), x ∈ Ω → ∀ (y : Audit.Bits), y ∈ Ω → f x y ≤ g x y + k) →
    Audit.Guards.pairSum Ω f ≤ Audit.Guards.pairSum Ω g + Ω.length * Ω.length * k
```

### 0202 · [Audit.Packing.pointwise](../MCSPAudit/MeanLoss.lean#L104)

```lean
∀ {Ω A : List Audit.Bits} {o : Audit.Program.Wire} {p : List Audit.Program.Op}
  {ids P : List Nat} {R b : Nat},
  Audit.Packing.Sample Ω A o p ids P R b →
    ∀ (s : Nat),
      2 * p.length * b < (s + 1) * (s + 1) →
        ∃ fs,
          ids.length + fs.length = p.length + 1 ∧
            ∀ (x : Audit.Bits),
              x ∈ Ω →
                ∀ (y : Audit.Bits),
                  y ∈ Ω →
                    Audit.Packing.dist ids x y + Audit.Repair.L p x y ≤
                      Audit.Packing.weighted fs x y +
                        Audit.Packing.K ids.length P.length R b s
```

### 0203 · [Audit.Packing.mean_raw](../MCSPAudit/MeanLoss.lean#L118)

```lean
∀ {Ω A : List Audit.Bits} {o : Audit.Program.Wire} {p : List Audit.Program.Op}
  {ids P : List Nat} {R b : Nat},
  Audit.Packing.Sample Ω A o p ids P R b →
    ∀ (s : Nat),
      2 * p.length * b < (s + 1) * (s + 1) →
        2 * Audit.Guards.pairSum Ω (Audit.Repair.L p) +
            Ω.length * Ω.length * (2 * ids.length) ≤
          Ω.length * Ω.length * (p.length + 1 + 2 * Audit.Packing.K ids.length P.length R b s)
```

### 0204 · [Audit.Packing.mean_loss](../MCSPAudit/MeanLoss.lean#L133)

```lean
∀ {Ω A : List Audit.Bits} {o : Audit.Program.Wire} {p : List Audit.Program.Op}
  {ids P : List Nat} {R b : Nat},
  Audit.Packing.Sample Ω A o p ids P R b →
    ∀ (s : Nat),
      2 * p.length * b < (s + 1) * (s + 1) →
        have k := Audit.Packing.K ids.length P.length R b s;
        2 * ids.length ≤ p.length + 1 + 2 * k ∧
          2 * Audit.Guards.pairSum Ω (Audit.Repair.L p) ≤
            Ω.length * (Ω.length * Audit.Packing.slack p.length ids.length k)
```

## NormalizePair

[Module](../MCSPAudit/NormalizePair.lean) · 7 named theorems

### 0205 · [Audit.Packing.spec_ok](../MCSPAudit/NormalizePair.lean#L20)

```lean
∀ (a b z : Nat) (k l r t c : Bool) (d : Audit.Bits),
  Audit.Packing.solves c (Audit.Packing.spec a b z k l r t) d →
    Audit.Packing.condition c (d a) (d b) (d z) k l r t
```

### 0206 · [Audit.Packing.table](../MCSPAudit/NormalizePair.lean#L27)

```lean
∀ (a b e f k c u v w : Bool),
  Audit.Packing.condition c u v w (!a) (a ^^ e) (b ^^ f)
      (Audit.Cut.logic k a b ^^ Audit.Cut.logic k e f) →
    Audit.Cut.logic k (Audit.Packing.pick c u a e) (Audit.Packing.pick c v b f) =
      Audit.Packing.pick c w (Audit.Cut.logic k a b) (Audit.Cut.logic k e f)
```

### 0207 · [Audit.Packing.signs](../MCSPAudit/NormalizePair.lean#L35)

```lean
∀ (c d x y s : Bool),
  (Audit.Packing.pick c d x y ^^ s) = Audit.Packing.pick c d (x ^^ s) (y ^^ s)
```

### 0208 · [Audit.Packing.next_value](../MCSPAudit/NormalizePair.lean#L43)

```lean
∀ (g : Audit.Program.Op) (x y : Audit.Bits) (f : Nat → Nat) (z : Nat) (c : Bool)
  (d : Audit.Bits),
  Audit.Packing.solves c (Audit.Packing.block g x y f z) d →
    Audit.Packing.out g (Audit.Packing.mix c d f x y) =
      Audit.Packing.pick c (d z) (Audit.Packing.out g x) (Audit.Packing.out g y)
```

### 0209 · [Audit.Packing.step_mix](../MCSPAudit/NormalizePair.lean#L58)

```lean
∀ (g : Audit.Program.Op) (x y : Audit.Bits) (f : Nat → Nat) (z : Nat) (c : Bool)
  (d : Audit.Bits),
  Audit.Packing.solves c (Audit.Packing.block g x y f z) d →
    Audit.Program.step g (Audit.Packing.mix c d f x y) =
      Audit.Packing.mix c d (Audit.Packing.update g f z) (Audit.Program.step g x)
        (Audit.Program.step g y)
```

### 0210 · [Audit.Packing.spec_cost](../MCSPAudit/NormalizePair.lean#L72)

```lean
∀ (a b z : Nat) (k l r t : Bool),
  (l = false → r = false → t = false) →
    (Audit.Packing.pins (Audit.Packing.spec a b z k l r t)).length + ((l ^^ r) && !t).toNat =
      l.toNat + r.toNat + t.toNat
```

### 0211 · [Audit.Packing.block_cost](../MCSPAudit/NormalizePair.lean#L77)

```lean
∀ (g : Audit.Program.Op) (x y : Audit.Bits) (f : Nat → Nat) (z : Nat),
  (Audit.Packing.pins (Audit.Packing.block g x y f z)).length +
      Audit.Repair.lost g (x g.left.src) (x g.right.src) (y g.left.src) (y g.right.src) =
    Audit.Packing.costIn g x y +
      Audit.Packing.diff (Audit.Packing.out g x) (Audit.Packing.out g y)
```

## Packing

[Module](../MCSPAudit/Packing.lean) · 4 named theorems

### 0212 · [Audit.Packing.private_rule](../MCSPAudit/Packing.lean#L33)

```lean
∀ (i : Nat) (r : Audit.Packing.Rule),
  List.count i r.pins = 1 →
    ¬Audit.Packing.Rule.ok false (Audit.Packing.unitMask i) r →
      ¬Audit.Packing.Rule.ok true (Audit.Packing.unitMask i) r →
        Nonempty (Audit.Packing.Extension i r)
```

### 0213 · [Audit.Packing.singles](../MCSPAudit/Packing.lean#L70)

```lean
∀ (v : List Nat),
  v.Nodup →
    ∀ (rs : Audit.Packing.Rules) (c : Bool),
      Audit.Packing.Pack v rs c
        (List.map Audit.Packing.unitMask (List.filter (Audit.Packing.allowed rs c) v))
```

### 0214 · [Audit.Packing.base](../MCSPAudit/Packing.lean#L83)

```lean
∀ (v : List Nat),
  v.Nodup →
    ∀ (rs : Audit.Packing.Rules),
      (∀ (i : Nat),
          i ∈ v →
            List.count i (Audit.Packing.pins rs) = 1 →
              Audit.Packing.solves false rs (Audit.Packing.unitMask i) ∨
                Audit.Packing.solves true rs (Audit.Packing.unitMask i)) →
        Audit.Packing.Packed v rs
```

### 0215 · [Audit.Packing.packing](../MCSPAudit/Packing.lean#L109)

```lean
∀ (v : List Nat), v.Nodup → ∀ (rs : Audit.Packing.Rules), Audit.Packing.Packed v rs
```

## PackingTests

[Module](../MCSPAudit/PackingTests.lean) · 4 named theorems

### 0216 · [Audit.Packing.Tests.padded](../MCSPAudit/PackingTests.lean#L18)

```lean
∀ (a : Audit.Bits), a ∈ Audit.Packing.Tests.words → ∀ (i : Nat), a (i + 3) = false
```

### 0217 · [Audit.Packing.Tests.valid](../MCSPAudit/PackingTests.lean#L22)

```lean
Audit.Packing.Sample [Audit.Packing.Tests.x, Audit.Packing.Tests.y] Audit.Packing.Tests.words
  Audit.Packing.Tests.port Audit.Packing.Tests.gates [0, 1, 2] [] 2 3
```

### 0218 · [Audit.Packing.Tests.nonzero](../MCSPAudit/PackingTests.lean#L52)

```lean
Audit.Repair.L Audit.Packing.Tests.gates Audit.Packing.Tests.x Audit.Packing.Tests.y = 1 ∧
  Audit.Packing.two true Audit.Packing.Tests.gates Audit.Packing.Tests.x
        Audit.Packing.Tests.y =
      1 ∧
    Audit.Guards.pairSum [Audit.Packing.Tests.x, Audit.Packing.Tests.y]
        (Audit.Repair.L Audit.Packing.Tests.gates) =
      2
```

### 0219 · [Audit.Packing.Tests.changed_and](../MCSPAudit/PackingTests.lean#L55)

```lean
Audit.Packing.two false [Audit.Cut.Examples.gate 0 0 1 true] Audit.Packing.Tests.x
    Audit.Packing.Tests.y =
  1
```

## PairBound

[Module](../MCSPAudit/PairBound.lean) · 6 named theorems

### 0220 · [Audit.Packing.total_weight](../MCSPAudit/PairBound.lean#L5)

```lean
∀ (v : List Nat) (ms : List Audit.Bits),
  Audit.Packing.disj ms → (List.map (Audit.Packing.weight v) ms).sum ≤ v.length
```

### 0221 · [Audit.Packing.discard](../MCSPAudit/PairBound.lean#L16)

```lean
∀ (v : List Nat) (ms : List Audit.Bits),
  Audit.Packing.disj ms →
    ∀ (R : Nat),
      ∃ ys,
        ys.Sublist ms ∧
          ms.length ≤ ys.length + v.length / (R + 1) ∧
            ∀ (d : Audit.Bits), d ∈ ys → Audit.Packing.weight v d ≤ R
```

### 0222 · [Audit.Packing.shorten](../MCSPAudit/PairBound.lean#L41)

```lean
∀ (v P : List Nat) (ms : List Audit.Bits),
  Audit.Packing.disj ms →
    ∀ (R : Nat),
      ∃ ys,
        ys.Sublist ms ∧
          ms.length ≤ ys.length + P.length + v.length / (R + 1) ∧
            ∀ (d : Audit.Bits), d ∈ ys → Audit.Packing.light v P R d
```

### 0223 · [Audit.Packing.ratio_square](../MCSPAudit/PairBound.lean#L51)

```lean
∀ {k j e : Nat}, Audit.Packing.Ratio k j e → (k - j) * (k - j) ≤ j * e
```

### 0224 · [Audit.Packing.corner_bound](../MCSPAudit/PairBound.lean#L69)

```lean
∀ (x y : Audit.Bits) (ids P : List Nat) (A : List Audit.Bits) (R b S s : Nat)
  (acc : Audit.Bits → Prop) (rs : Audit.Packing.Rules) (c : Bool) (ms : List Audit.Bits),
  (∀ (i : Nat), x i ≠ y i → i ∈ ids) →
    Audit.Packing.Pack (Audit.Packing.changed ids x y) rs c ms →
      List.length rs ≤ S →
        Audit.Packing.mix c Audit.Packing.zero id x y ∈ A →
          Audit.Packing.ShortLocal A ids P R acc →
            (∀ (d : Audit.Bits),
                Audit.Packing.solves c rs d → acc (Audit.Packing.mix c d id x y)) →
              A.length < 2 ^ (b + 1) →
                2 * S * b < (s + 1) * (s + 1) →
                  ms.length ≤ ids.length / (R + 1) + P.length + b + s
```

### 0225 · [Audit.Packing.pair_bound](../MCSPAudit/PairBound.lean#L97)

```lean
∀ (o : Audit.Program.Wire) (p : List Audit.Program.Op) (x y : Audit.Bits) (ids P : List Nat)
  (A : List Audit.Bits) (R b s : Nat),
  ids.Nodup →
    (∀ (i : Nat), x i ≠ y i → i ∈ ids) →
      x ∈ A →
        y ∈ A →
          Audit.Program.run o p x = true →
            Audit.Program.run o p y = true →
              (Audit.Packing.ShortLocal A ids P R fun z => Audit.Program.run o p z = true) →
                A.length < 2 ^ (b + 1) →
                  2 * p.length * b < (s + 1) * (s + 1) →
                    2 * Audit.Packing.dist ids x y + Audit.Packing.changes p x y +
                        Audit.Repair.L p x y ≤
                      Audit.Packing.incidence p x y +
                        Audit.Packing.K ids.length P.length R b s
```

## PairModel

[Module](../MCSPAudit/PairModel.lean) · 5 named theorems

### 0226 · [Audit.Packing.fresh](../MCSPAudit/PairModel.lean#L13)

```lean
∀ (v : List Nat), ∃ z, ¬z ∈ v
```

### 0227 · [Audit.Packing.next_domain](../MCSPAudit/PairModel.lean#L24)

```lean
∀ (g : Audit.Program.Op) (x y : Audit.Bits) (f : Nat → Nat) (v : List Nat) (z : Nat),
  Audit.Packing.domain x y f v →
    Audit.Packing.domain (Audit.Program.step g x) (Audit.Program.step g y)
      (Audit.Packing.update g f z) (Audit.Packing.extend v g x y z)
```

### 0228 · [Audit.Packing.next_zero](../MCSPAudit/PairModel.lean#L37)

```lean
∀ (g : Audit.Program.Op) (x y : Audit.Bits) (f : Nat → Nat) (v : List Nat) (z : Nat),
  Audit.Packing.domain x y f v →
    ∀ (c : Bool) (d : Audit.Bits),
      Audit.Packing.solves c (Audit.Packing.block g x y f z) d →
        Audit.Packing.vanishes d v → Audit.Packing.vanishes d (Audit.Packing.extend v g x y z)
```

### 0229 · [Audit.Packing.buildModel](../MCSPAudit/PairModel.lean#L75)

```lean
∀ (o : Audit.Program.Wire) (p : List Audit.Program.Op) (x y : Audit.Bits) (f : Nat → Nat)
  (v : List Nat),
  v.Nodup →
    Audit.Packing.domain x y f v →
      Audit.Program.run o p y = Audit.Program.run o p x →
        ∃ w rs, Audit.Packing.Model o p x y f v w rs
```

### 0230 · [Audit.Packing.pack_pair](../MCSPAudit/PairModel.lean#L143)

```lean
∀ (o : Audit.Program.Wire) (p : List Audit.Program.Op) (x y : Audit.Bits) (ids : List Nat),
  ids.Nodup →
    (∀ (i : Nat), x i ≠ y i → i ∈ ids) →
      Audit.Program.run o p y = Audit.Program.run o p x →
        ∃ rs xs ys, Audit.Packing.PairMoves o p x y ids rs xs ys
```

## Section3

[Module](../MCSPAudit/Section3.lean) · 7 named theorems

### 0231 · [Audit.Packing.existsRoot](../MCSPAudit/Section3.lean#L5)

```lean
∀ (n : Nat), ∃ s, s * s ≤ n ∧ n < (s + 1) * (s + 1)
```

### 0232 · [Audit.Packing.root_bounds](../MCSPAudit/Section3.lean#L18)

```lean
∀ (n : Nat),
  Audit.Packing.root n * Audit.Packing.root n ≤ n ∧
    n < (Audit.Packing.root n + 1) * (Audit.Packing.root n + 1)
```

### 0233 · [Audit.Packing.expectation](../MCSPAudit/Section3.lean#L25)

```lean
∀ {Ω A : List Audit.Bits} {o : Audit.Program.Wire} {prog : List Audit.Program.Op}
  {ids P : List Nat} {R b : Nat},
  Audit.Packing.Sample Ω A o prog ids P R b →
    have k := Audit.Packing.lossK prog.length ids.length P.length R b;
    2 * ids.length ≤ prog.length + 1 + 2 * k ∧
      2 * Audit.Guards.pairSum Ω (Audit.Repair.L prog) ≤
        Ω.length * (Ω.length * Audit.Packing.slack prog.length ids.length k)
```

### 0234 · [Audit.Packing.paper_budget](../MCSPAudit/Section3.lean#L31)

```lean
∀ {Ω A : List Audit.Bits} {o : Audit.Program.Wire} {prog : List Audit.Program.Op}
  {ids P : List Nat} {R b : Nat},
  Audit.Packing.Sample Ω A o prog ids P R b →
    prog.length ≤ 3 * ids.length →
      have k :=
        Audit.Packing.K ids.length P.length R b (Audit.Packing.root (6 * ids.length * b));
      2 * ids.length ≤ prog.length + 1 + 2 * k ∧
        2 * Audit.Guards.pairSum Ω (Audit.Repair.L prog) ≤
          Ω.length * (Ω.length * Audit.Packing.slack prog.length ids.length k)
```

### 0235 · [Audit.Packing.outside](../MCSPAudit/Section3.lean#L39)

```lean
∀ {ids P : List Nat} (i : Nat),
  i ∈ Audit.Packing.free ids P → ∀ (k : Nat), k ∈ P ∨ ¬k ∈ ids → i ≠ k
```

### 0236 · [Audit.Packing.short_local](../MCSPAudit/Section3.lean#L43)

```lean
∀ {A : List Audit.Bits} {ids P : List Nat} {R : Nat} {f : Audit.Bits → Prop},
  Audit.Packing.ShortLocal A ids P R f →
    ids.Nodup → 2 ≤ R → Audit.Local A (Audit.Packing.free ids P) f
```

### 0237 · [Audit.Packing.combined](../MCSPAudit/Section3.lean#L76)

```lean
∀ {Ω A : List Audit.Bits} {o : Audit.Program.Wire} {prog : List Audit.Program.Op}
  {ids P : List Nat} {R b : Nat},
  Audit.Packing.Sample Ω A o prog ids P R b →
    2 ≤ R →
      ∀ (w : Audit.Repair.Guesses) (B : Nat),
        0 < B →
          Audit.Guards.Uniform Ω →
            Audit.Repair.Projections Ω (Audit.Cut.prepared o prog (Audit.Repair.advice w) B)
                B →
              have k := Audit.Packing.lossK prog.length ids.length P.length R b;
              have τ := Audit.Packing.slack prog.length ids.length k;
              7 * (Ω.length * Audit.Program.ands prog) + 16 * (Ω.length * ids.length) ≤
                8 *
                  (Ω.length * prog.length +
                            2 *
                              (Ω.length * P.length +
                                Ω.length * Audit.Packing.columnBits A.length b) +
                          3 * Ω.length +
                        25 * (Ω.length * Audit.Repair.H o prog w B) +
                      44 * (Ω.length * τ) +
                    238 * Audit.total Ω (Audit.Repair.U o prog w))
```

## Selection

[Module](../MCSPAudit/Selection.lean) · 10 named theorems

### 0238 · [Audit.Packing.exchange](../MCSPAudit/Selection.lean#L14)

```lean
∀ {α β : Type} (xs : List α) (ys : List β) (f : α → β → Bool),
  (List.map (fun x => List.countP (f x) ys) xs).sum =
    (List.map (fun y => List.countP (fun x => f x y) xs) ys).sum
```

### 0239 · [Audit.Packing.touch_cap](../MCSPAudit/Selection.lean#L30)

```lean
∀ (ms : List Audit.Bits),
  Audit.Packing.disj ms →
    ∀ (r : Audit.Packing.Rule), List.countP (fun d => Audit.Packing.Rule.touch d r) ms ≤ 2
```

### 0240 · [Audit.Packing.budget](../MCSPAudit/Selection.lean#L37)

```lean
∀ (rs : Audit.Packing.Rules) (ms : List Audit.Bits),
  Audit.Packing.disj ms → (List.map (Audit.Packing.fee rs) ms).sum ≤ 2 * List.length rs
```

### 0241 · [Audit.Packing.neighbors](../MCSPAudit/Selection.lean#L47)

```lean
∀ (rs : Audit.Packing.Rules) (d : Audit.Bits) (ms : List Audit.Bits),
  Audit.Packing.disj (d :: ms) →
    (List.filter (Audit.Packing.conflict rs d) ms).length ≤ Audit.Packing.fee rs d
```

### 0242 · [Audit.Packing.min_head](../MCSPAudit/Selection.lean#L67)

```lean
∀ (ms : List Audit.Bits) (f : Audit.Bits → Nat),
  ms ≠ [] → ∃ a ts, ms.Perm (a :: ts) ∧ ∀ (d : Audit.Bits), d ∈ ts → f a ≤ f d
```

### 0243 · [Audit.Packing.perm_sum](../MCSPAudit/Selection.lean#L77)

```lean
∀ {α : Type} {xs ys : List α},
  xs.Perm ys → ∀ (f : α → Nat), (List.map f xs).sum = (List.map f ys).sum
```

### 0244 · [Audit.Packing.cheap](../MCSPAudit/Selection.lean#L85)

```lean
∀ (rs : Audit.Packing.Rules) (d : Audit.Bits) (xs : List Audit.Bits),
  (∀ (e : Audit.Bits), e ∈ xs → Audit.Packing.fee rs d ≤ Audit.Packing.fee rs e) →
    xs.length * Audit.Packing.fee rs d ≤ (List.map (Audit.Packing.fee rs) xs).sum
```

### 0245 · [Audit.Packing.square](../MCSPAudit/Selection.lean#L96)

```lean
∀ (a b : Nat), 2 * a * b ≤ a * a + b * b
```

### 0246 · [Audit.Packing.enlarge](../MCSPAudit/Selection.lean#L107)

```lean
∀ {k j e n m s : Nat},
  Audit.Packing.Ratio k j e →
    n * n ≤ s → m = n + 1 + k → Audit.Packing.Ratio m (j + 1) (s + e)
```

### 0247 · [Audit.Packing.greedy](../MCSPAudit/Selection.lean#L116)

```lean
∀ (rs : Audit.Packing.Rules) (ms : List Audit.Bits),
  Audit.Packing.disj ms →
    ∃ ys,
      ys ⊆ ms ∧
        Audit.Packing.disj ys ∧
          Audit.Packing.compatible rs ys ∧
            Audit.Packing.Ratio ms.length ys.length (List.map (Audit.Packing.fee rs) ms).sum
```

## SourceLoss

[Module](../MCSPAudit/SourceLoss.lean) · 2 named theorems

### 0248 · [Audit.Packing.identity](../MCSPAudit/SourceLoss.lean#L5)

```lean
∀ (o : Audit.Program.Wire) (p : List Audit.Program.Op) (ids : List Nat),
  Audit.Repair.Live o p →
    ids.Nodup →
      (∀ (i : Nat), i ∈ ids → 0 < Audit.Repair.consumers o i p) →
        ∃ fs,
          ids.length + fs.length = p.length + 1 ∧
            ∀ (x y : Audit.Bits),
              Audit.Program.run o p x = Audit.Program.run o p y →
                Audit.Packing.dist ids x y + Audit.Packing.weighted fs x y =
                  Audit.Packing.two false p x y + 2 * Audit.Packing.two true p x y +
                    Audit.Repair.L p x y
```

### 0249 · [Audit.Packing.source_expectation](../MCSPAudit/SourceLoss.lean#L19)

```lean
∀ (o : Audit.Program.Wire) (c : List Audit.Cut.Binary) (Ω A : List Audit.Bits)
  (ids P : List Nat) (R b : Nat),
  0 < Ω.length →
    ids.Nodup →
      (∀ (i : Nat),
          i ∈ ids →
            ∃ a b,
              (∀ (j : Nat), j ≠ i → a j = b j) ∧
                Audit.Cut.original o c a ≠ Audit.Cut.original o c b) →
        (∀ (x : Audit.Bits),
            x ∈ Ω → ∀ (y : Audit.Bits), y ∈ Ω → ∀ (i : Nat), x i ≠ y i → i ∈ ids) →
          Audit.Packing.Balanced Ω ids →
            Ω ⊆ A →
              (∀ (x : Audit.Bits), x ∈ Ω → Audit.Cut.original o c x = true) →
                (Audit.Packing.ShortLocal A ids P R fun x =>
                    Audit.Cut.original o c x = true) →
                  A.length < 2 ^ (b + 1) →
                    have q := Audit.Repair.core o c;
                    have k := Audit.Packing.lossK q.length ids.length P.length R b;
                    q.length ≤ c.length ∧
                      (∀ (x : Audit.Bits),
                          Audit.Program.run o q x = Audit.Cut.original o c x) ∧
                        Audit.Packing.Sample Ω A o q ids P R b ∧
                          2 * ids.length ≤ q.length + 1 + 2 * k ∧
                            2 * Audit.Guards.pairSum Ω (Audit.Repair.L q) ≤
                              Ω.length *
                                (Ω.length * Audit.Packing.slack q.length ids.length k)
```

## Superpose

[Module](../MCSPAudit/Superpose.lean) · 5 named theorems

### 0250 · [Audit.Packing.superpose](../MCSPAudit/Superpose.lean#L14)

```lean
∀ (c : Bool) (r : Audit.Packing.Rule) (a d : Audit.Bits),
  Audit.Packing.Rule.ok c a r →
    Audit.Packing.Rule.ok c d r →
      (Audit.Packing.Rule.touch a r = true → Audit.Packing.Rule.touch d r = false) →
        Audit.Packing.Rule.ok c (Audit.Program.add a d) r
```

### 0251 · [Audit.Packing.flip_dist](../MCSPAudit/Superpose.lean#L26)

```lean
∀ (ids : List Nat) (c : Bool) (a d x y : Audit.Bits),
  Audit.Packing.dist ids (Audit.Packing.mix c a id x y)
      (Audit.Packing.mix c (Audit.Program.add a d) id x y) ≤
    Audit.Packing.weight ids d
```

### 0252 · [Audit.Packing.local_slice](../MCSPAudit/Superpose.lean#L34)

```lean
∀ {A : List Audit.Bits} {ids P : List Nat} {R : Nat} {acc : Audit.Bits → Prop},
  Audit.Packing.ShortLocal A ids P R acc →
    ∀ (i : Nat) (f : Bool → Bool),
      Audit.Packing.ShortLocal (List.filter (fun z => f (z i)) A) ids (i :: P) R acc
```

### 0253 · [Audit.Packing.separate](../MCSPAudit/Superpose.lean#L46)

```lean
∀ {α : Type} {f : α → Bool} {a : α} {xs : List α},
  List.countP f (a :: xs) ≤ 1 → f a = true → ∀ (d : α), d ∈ xs → f d = false
```

### 0254 · [Audit.Packing.dictionary](../MCSPAudit/Superpose.lean#L51)

```lean
∀ (x y : Audit.Bits) (ids : List Nat) (R : Nat) (acc : Audit.Bits → Prop) (c : Bool)
  (rs : Audit.Packing.Rules) (ms : List Audit.Bits),
  (∀ (i : Nat), x i ≠ y i → i ∈ ids) →
    (∀ (d : Audit.Bits), Audit.Packing.solves c rs d → acc (Audit.Packing.mix c d id x y)) →
      Audit.Packing.Pack (Audit.Packing.changed ids x y) rs c ms →
        Audit.Packing.compatible rs ms →
          ∀ (A : List Audit.Bits) (P : List Nat),
            Audit.Packing.ShortLocal A ids P R acc →
              (∀ (d : Audit.Bits), d ∈ ms → Audit.Packing.light ids P R d) →
                ∀ (a : Audit.Bits),
                  Audit.Packing.solves c rs a →
                    Audit.Packing.apart a rs ms →
                      Audit.Packing.mix c a id x y ∈ A → 2 ^ ms.length ≤ A.length
```

## WireIdentity

[Module](../MCSPAudit/WireIdentity.lean) · 9 named theorems

### 0255 · [Audit.Packing.read_count](../MCSPAudit/WireIdentity.lean#L14)

```lean
∀ (o : Audit.Program.Wire) (p : List Audit.Program.Op) (i : Nat),
  List.count i (Audit.Packing.demand o p) = Audit.Repair.consumers o i p
```

### 0256 · [Audit.Packing.dist_cons](../MCSPAudit/WireIdentity.lean#L29)

```lean
∀ (j : Nat) (us : List Nat) (x y : Audit.Bits),
  Audit.Packing.dist (j :: us) x y =
    Audit.Packing.diff (x j) (y j) + Audit.Packing.dist us x y
```

### 0257 · [Audit.Packing.wt_cons](../MCSPAudit/WireIdentity.lean#L35)

```lean
∀ (f : Audit.Packing.Signal) (fs : List Audit.Packing.Signal) (x y : Audit.Bits),
  Audit.Packing.weighted (f :: fs) x y =
    Audit.Packing.diff (f x) (f y) + Audit.Packing.weighted fs x y
```

### 0258 · [Audit.Packing.dist_perm](../MCSPAudit/WireIdentity.lean#L41)

```lean
∀ {a b : List Nat},
  a.Perm b → ∀ (x y : Audit.Bits), Audit.Packing.dist a x y = Audit.Packing.dist b x y
```

### 0259 · [Audit.Packing.split_write](../MCSPAudit/WireIdentity.lean#L44)

```lean
∀ (g : Audit.Program.Op) (us : List Nat),
  ∃ fs,
    (Audit.Packing.unusedBy g.dst us).length + fs.length = us.length ∧
      ∀ (x y : Audit.Bits),
        Audit.Packing.dist us (Audit.Program.step g x) (Audit.Program.step g y) =
          Audit.Packing.dist (Audit.Packing.unusedBy g.dst us) x y +
            Audit.Packing.weighted fs x y
```

### 0260 · [Audit.Packing.step_identity](../MCSPAudit/WireIdentity.lean#L67)

```lean
∀ (g : Audit.Program.Op) (us : List Nat),
  g.dst ∈ us →
    ∃ fs,
      (Audit.Packing.unusedBy g.dst us).length + fs.length + 1 = us.length ∧
        ∀ (x y : Audit.Bits),
          Audit.Packing.dist us (Audit.Program.step g x) (Audit.Program.step g y) =
            Audit.Packing.diff (Audit.Packing.out g x) (Audit.Packing.out g y) +
                Audit.Packing.dist (Audit.Packing.unusedBy g.dst us) x y +
              Audit.Packing.weighted fs x y
```

### 0261 · [Audit.Packing.account](../MCSPAudit/WireIdentity.lean#L81)

```lean
∀ (o : Audit.Program.Wire) (p : List Audit.Program.Op),
  Audit.Repair.Live o p →
    ∃ fs,
      (Audit.Packing.demand o p).length + fs.length = p.length + 1 ∧
        ∀ (x y : Audit.Bits),
          Audit.Packing.incidence p x y +
              Audit.Packing.diff (Audit.Program.run o p x) (Audit.Program.run o p y) =
            Audit.Packing.changes p x y + Audit.Packing.dist (Audit.Packing.demand o p) x y +
              Audit.Packing.weighted fs x y
```

### 0262 · [Audit.Packing.reserve](../MCSPAudit/WireIdentity.lean#L108)

```lean
∀ (ids us : List Nat), ids.Nodup → ids ⊆ us → ∃ rest, us.Perm (ids ++ rest)
```

### 0263 · [Audit.Packing.wires](../MCSPAudit/WireIdentity.lean#L124)

```lean
∀ (o : Audit.Program.Wire) (p : List Audit.Program.Op),
  Audit.Repair.Live o p →
    ∀ (ids : List Nat),
      ids.Nodup →
        (∀ (i : Nat), i ∈ ids → 0 < Audit.Repair.consumers o i p) →
          ∃ fs,
            ids.length + fs.length = p.length + 1 ∧
              ∀ (x y : Audit.Bits),
                Audit.Packing.incidence p x y +
                    Audit.Packing.diff (Audit.Program.run o p x) (Audit.Program.run o p y) =
                  Audit.Packing.changes p x y + Audit.Packing.dist ids x y +
                    Audit.Packing.weighted fs x y
```
