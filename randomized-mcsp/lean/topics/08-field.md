# 08 · The local map over the field of 512 elements

[Catalogue](README.md) · [Guide](../README.md) · [Start in FieldEnd](../MCSPAudit/FieldEnd.lean)

12 modules · 48 theorems · Draft 8

Verify the binary decoder and the field operations on all ordered symbol pairs.

The types below are pretty-printed from the imported Lean environment. Open a source line for local notation, definitions and the proof.

[FieldCertificate](#fieldcertificate) · [FieldControls](#fieldcontrols) · [FieldCycle](#fieldcycle) · [FieldEnd](#fieldend) · [FieldFast](#fieldfast) · [FieldIdentity](#fieldidentity) · [FieldLaws](#fieldlaws) · [FieldMasks](#fieldmasks) · [FieldMul](#fieldmul) · [FieldOps](#fieldops) · [FieldRun](#fieldrun) · [FieldShift](#fieldshift)

## FieldCertificate

[Module](../MCSPAudit/FieldCertificate.lean) · 3 named theorems

### 0643 · [Audit.C8.F512.field](../MCSPAudit/FieldCertificate.lean#L19)

```lean
Audit.C8.F512.FieldLaws
```

### 0644 · [Audit.C8.F512.field_and_map](../MCSPAudit/FieldCertificate.lean#L30)

```lean
Audit.C8.F512.FieldLaws ∧
  Audit.C8.Inner.mix Audit.C8.F512.operations = Audit.C8.Inner.polar Audit.C8.F512.mul
```

### 0645 · [Audit.C8.F512.binary_codes](../MCSPAudit/FieldCertificate.lean#L32)

```lean
∀ {P g : Nat → Nat},
  Audit.C8.Inner.FilteredTower P g Audit.C8.F512.mul → Audit.C8.Proposition15 P g
```

## FieldControls

[Module](../MCSPAudit/FieldControls.lean) · 4 named theorems

### 0646 · [Audit.C8.F512.run_last](../MCSPAudit/FieldControls.lean#L5)

```lean
∀ (l : List Audit.C8.Inner.Op) (p : Audit.C8.Inner.Op) (x : Audit.C8.Inner.Block),
  Audit.C8.Inner.run (l ++ [p]) x = Audit.C8.Inner.step p (Audit.C8.Inner.run l x)
```

### 0647 · [Audit.C8.F512.last_row](../MCSPAudit/FieldControls.lean#L12)

```lean
Audit.C8.F512.operations.getLast? = some (0, 1)
```

### 0648 · [Audit.C8.F512.missing_last](../MCSPAudit/FieldControls.lean#L16)

```lean
Audit.C8.Inner.mix Audit.C8.F512.operations.dropLast 0 Audit.C8.F512.one Audit.C8.F512.one 1 =
    true ∧
  Audit.C8.Inner.polar Audit.C8.F512.mul 0 Audit.C8.F512.one Audit.C8.F512.one 1 = false
```

### 0649 · [Audit.C8.F512.feedback](../MCSPAudit/FieldControls.lean#L37)

```lean
Audit.C8.Inner.mix Audit.C8.F512.operations 0 (Audit.C8.F512.bits 256)
      (Audit.C8.F512.bits 2) =
    Audit.C8.F512.bits 17 ∧
  Audit.C8.Inner.mix Audit.C8.F512.operations 0 (Audit.C8.F512.bits 256)
      (Audit.C8.F512.bits 2) ≠
    Audit.C8.F512.bits 1
```

## FieldCycle

[Module](../MCSPAudit/FieldCycle.lean) · 9 named theorems

### 0650 · [Audit.C8.F512.full_bits](../MCSPAudit/FieldCycle.lean#L7)

```lean
∀ (x : Audit.C8.Inner.Symbol), ∃ n, n < 512 ∧ Audit.C8.F512.bits n = x
```

### 0651 · [Audit.C8.F512.bits_inj](../MCSPAudit/FieldCycle.lean#L11)

```lean
∀ (i j : Fin 512), Audit.C8.F512.bits ↑i = Audit.C8.F512.bits ↑j → i = j
```

### 0652 · [Audit.C8.F512.cardinal](../MCSPAudit/FieldCycle.lean#L22)

```lean
∃ B, B.pts.length = 512
```

### 0653 · [Audit.C8.F512.bits_shift](../MCSPAudit/FieldCycle.lean#L33)

```lean
∀ (n : Nat),
  Audit.C8.F512.bits (Audit.C8.F512.shift n) = Audit.C8.F512.xt (Audit.C8.F512.bits n)
```

### 0654 · [Audit.C8.F512.cycle](../MCSPAudit/FieldCycle.lean#L54)

```lean
Audit.C8.F512.word 511 = 1 ∧ Audit.C8.F512.marked 511 ||| 1 = 2 ^ 512 - 1
```

### 0655 · [Audit.C8.F512.marked_mem](../MCSPAudit/FieldCycle.lean#L56)

```lean
∀ {i : Nat} (n : Nat),
  (Audit.C8.F512.marked n).testBit i = true → ∃ k, k < n ∧ Audit.C8.F512.word k = i
```

### 0656 · [Audit.C8.F512.primitive](../MCSPAudit/FieldCycle.lean#L67)

```lean
∀ (x : Audit.C8.Inner.Symbol),
  x ≠ Audit.C8.nilV → ∃ k, k < 511 ∧ Audit.C8.F512.bits (Audit.C8.F512.word k) = x
```

### 0657 · [Audit.C8.F512.word_mul](../MCSPAudit/FieldCycle.lean#L77)

```lean
∀ (n m : Nat),
  Audit.C8.F512.mul (Audit.C8.F512.bits (Audit.C8.F512.word n))
      (Audit.C8.F512.bits (Audit.C8.F512.word m)) =
    Audit.C8.F512.bits (Audit.C8.F512.word (n + m))
```

### 0658 · [Audit.C8.F512.inverse](../MCSPAudit/FieldCycle.lean#L87)

```lean
∀ (x : Audit.C8.Inner.Symbol),
  x ≠ Audit.C8.nilV → ∃ y, Audit.C8.F512.mul x y = Audit.C8.F512.one
```

## FieldEnd

[Module](../MCSPAudit/FieldEnd.lean) · 1 named theorems

### 0659 · [Audit.C8.F512.tower_to_spectrum](../MCSPAudit/FieldEnd.lean#L8)

```lean
∀ {P g : Nat → Nat} {d₀ : Nat},
  Audit.C8.Asymptotic P g d₀ →
    Audit.C8.Inner.FilteredTower P g Audit.C8.F512.mul →
      ∃ K,
        ∀ (m h : Nat),
          1 ≤ m →
            1 ≤ h →
              ∃ β B E d s,
                Audit.C8.Fast m h K 810 B E d ∧
                  Audit.C8.Cost E s ∧
                    s ^ h ≤ (2 * h * (2 * K) ^ h) ^ h * m ^ (h + 1) ∧
                      ∀ (v : Fin m → Audit.Spec.Test.Column) (ids : Audit.Row)
                        (inputs Ω : List Audit.Bits),
                        Audit.C8.Ready ids inputs (Audit.C8.finGrid m) v →
                          Audit.C8.SampleSpace Ω ids (Audit.C8.columns B E v) inputs →
                            Audit.Spec.Test.Data Ω ids (Audit.C8.columns B E v) ↑d ∧
                              Audit.Spec.Spectrum Ω ids
                                  (Audit.Spec.Test.noise ids (Audit.C8.columns B E v))
                                  (48 * ↑d) ∧
                                ∀ (u : Audit.Packing.Signal),
                                  have ns :=
                                    Audit.Spec.Test.noise ids (Audit.C8.columns B E v);
                                  3 * Audit.Spec.mass ns *
                                      (Audit.Spec.mass Ω ^ 2 -
                                        Audit.Spec.energy ids (Audit.Spec.coef Ω u)) ≤
                                    4 * ↑(810 ^ h) *
                                      (Audit.Spec.mass ns * Audit.Spec.mass Ω ^ 2 +
                                        2 * Audit.Spec.mass Ω * Audit.Spec.corr Ω ns u)
```

## FieldFast

[Module](../MCSPAudit/FieldFast.lean) · 1 named theorems

### 0660 · [Audit.C8.F512.fold_eq](../MCSPAudit/FieldFast.lean#L15)

```lean
∀ (l : List Audit.C8.Inner.Op) (x : Audit.C8.F512.Wide),
  Audit.C8.F512.fold l x = Audit.C8.F512.runN l x
```

## FieldIdentity

[Module](../MCSPAudit/FieldIdentity.lean) · 2 named theorems

### 0661 · [Audit.C8.F512.all_columns](../MCSPAudit/FieldIdentity.lean#L11)

```lean
∀ (t : Fin 5) (i : Fin 9),
  Audit.C8.F512.cut
      (Audit.C8.F512.fold Audit.C8.F512.operations
        (Audit.C8.F512.start Audit.C8.F512.X Audit.C8.F512.Y))
      t i =
    Audit.C8.F512.rhs t Audit.C8.F512.X Audit.C8.F512.Y i
```

### 0662 · [Audit.C8.F512.local_map](../MCSPAudit/FieldIdentity.lean#L15)

```lean
Audit.C8.Inner.mix Audit.C8.F512.operations = Audit.C8.Inner.polar Audit.C8.F512.mul
```

## FieldLaws

[Module](../MCSPAudit/FieldLaws.lean) · 10 named theorems

### 0663 · [Audit.C8.F512.comm](../MCSPAudit/FieldLaws.lean#L7)

```lean
∀ (x y : Audit.C8.Inner.Symbol), Audit.C8.F512.mul x y = Audit.C8.F512.mul y x
```

### 0664 · [Audit.C8.F512.xt_zero](../MCSPAudit/FieldLaws.lean#L14)

```lean
Audit.C8.F512.xt Audit.C8.nilV = Audit.C8.nilV
```

### 0665 · [Audit.C8.F512.xt_add](../MCSPAudit/FieldLaws.lean#L17)

```lean
∀ (x y : Audit.C8.Inner.Symbol),
  Audit.C8.F512.xt (Audit.C8.add x y) = Audit.C8.add (Audit.C8.F512.xt x) (Audit.C8.F512.xt y)
```

### 0666 · [Audit.C8.F512.xt_scale](../MCSPAudit/FieldLaws.lean#L27)

```lean
∀ (b : Bool) (x : Audit.C8.Inner.Symbol),
  Audit.C8.F512.xt (Audit.C8.scale b x) = Audit.C8.scale b (Audit.C8.F512.xt x)
```

### 0667 · [Audit.C8.F512.xt_mul](../MCSPAudit/FieldLaws.lean#L33)

```lean
∀ (x y : Audit.C8.Inner.Symbol),
  Audit.C8.F512.mul (Audit.C8.F512.xt x) y = Audit.C8.F512.xt (Audit.C8.F512.mul x y)
```

### 0668 · [Audit.C8.F512.add_mul](../MCSPAudit/FieldLaws.lean#L40)

```lean
∀ (x y z : Audit.C8.Inner.Symbol),
  Audit.C8.F512.mul (Audit.C8.add x y) z =
    Audit.C8.add (Audit.C8.F512.mul x z) (Audit.C8.F512.mul y z)
```

### 0669 · [Audit.C8.F512.zero_mul](../MCSPAudit/FieldLaws.lean#L51)

```lean
∀ (x : Audit.C8.Inner.Symbol), Audit.C8.F512.mul Audit.C8.nilV x = Audit.C8.nilV
```

### 0670 · [Audit.C8.F512.scale_mul](../MCSPAudit/FieldLaws.lean#L56)

```lean
∀ (b : Bool) (x y : Audit.C8.Inner.Symbol),
  Audit.C8.F512.mul (Audit.C8.scale b x) y = Audit.C8.scale b (Audit.C8.F512.mul x y)
```

### 0671 · [Audit.C8.F512.assoc](../MCSPAudit/FieldLaws.lean#L62)

```lean
∀ (x y z : Audit.C8.Inner.Symbol),
  Audit.C8.F512.mul (Audit.C8.F512.mul x y) z = Audit.C8.F512.mul x (Audit.C8.F512.mul y z)
```

### 0672 · [Audit.C8.F512.mul_one](../MCSPAudit/FieldLaws.lean#L70)

```lean
∀ (x : Audit.C8.Inner.Symbol), Audit.C8.F512.mul x Audit.C8.F512.one = x
```

## FieldMasks

[Module](../MCSPAudit/FieldMasks.lean) · 3 named theorems

### 0673 · [Audit.C8.F512.mask_bit](../MCSPAudit/FieldMasks.lean#L14)

```lean
∀ {n i k : Nat}, i < n → k < 2 ^ n → (Audit.C8.F512.mask n i).testBit k = k.testBit i
```

### 0674 · [Audit.C8.F512.address](../MCSPAudit/FieldMasks.lean#L43)

```lean
∀ (n : Nat) (v : Nat → Bool), ∃ k, k < 2 ^ n ∧ ∀ (i : Nat), i < n → k.testBit i = v i
```

### 0675 · [Audit.C8.F512.covers](../MCSPAudit/FieldMasks.lean#L71)

```lean
∀ (x y : Audit.C8.Inner.Symbol),
  ∃ k,
    k < 262144 ∧
      Audit.C8.F512.atBit k Audit.C8.F512.X = x ∧ Audit.C8.F512.atBit k Audit.C8.F512.Y = y
```

## FieldMul

[Module](../MCSPAudit/FieldMul.lean) · 5 named theorems

### 0676 · [Audit.C8.F512.xt_ok](../MCSPAudit/FieldMul.lean#L28)

```lean
∀ (k : Nat) (x : Audit.C8.F512.Nine),
  Audit.C8.F512.atBit k (Audit.C8.F512.xtN x) = Audit.C8.F512.xt (Audit.C8.F512.atBit k x)
```

### 0677 · [Audit.C8.F512.horner_ok](../MCSPAudit/FieldMul.lean#L35)

```lean
∀ (k : Nat) (x y : Audit.C8.F512.Nine) (n : Nat),
  Audit.C8.F512.atBit k (Audit.C8.F512.hornerN x y n) =
    Audit.C8.F512.horner (Audit.C8.F512.atBit k x) (Audit.C8.F512.atBit k y) n
```

### 0678 · [Audit.C8.F512.mul_ok](../MCSPAudit/FieldMul.lean#L44)

```lean
∀ (k : Nat) (x y : Audit.C8.F512.Nine),
  Audit.C8.F512.atBit k (Audit.C8.F512.mulN x y) =
    Audit.C8.F512.mul (Audit.C8.F512.atBit k x) (Audit.C8.F512.atBit k y)
```

### 0679 · [Audit.C8.F512.pow_ok](../MCSPAudit/FieldMul.lean#L51)

```lean
∀ (k n : Nat) (x : Audit.C8.F512.Nine),
  Audit.C8.F512.atBit k (Audit.C8.F512.powN n x) =
    Audit.C8.Inner.frob Audit.C8.F512.mul n (Audit.C8.F512.atBit k x)
```

### 0680 · [Audit.C8.F512.right_ok](../MCSPAudit/FieldMul.lean#L61)

```lean
∀ (k : Nat) (t : Fin 5) (x y : Audit.C8.F512.Nine),
  Audit.C8.F512.atBit k (Audit.C8.F512.rhs t x y) =
    Audit.C8.Inner.polar Audit.C8.F512.mul t (Audit.C8.F512.atBit k x)
      (Audit.C8.F512.atBit k y)
```

## FieldOps

[Module](../MCSPAudit/FieldOps.lean) · 1 named theorems

### 0681 · [Audit.C8.F512.count_ops](../MCSPAudit/FieldOps.lean#L109)

```lean
Audit.C8.F512.operations.length = 1014
```

## FieldRun

[Module](../MCSPAudit/FieldRun.lean) · 3 named theorems

### 0682 · [Audit.C8.F512.start_ok](../MCSPAudit/FieldRun.lean#L12)

```lean
∀ (x y : Audit.C8.F512.Nine) (k : Nat),
  Audit.C8.F512.atBit k (Audit.C8.F512.start x y) =
    Audit.C8.prodV (Audit.C8.Inner.phi (Audit.C8.F512.atBit k x))
      (Audit.C8.Inner.phi (Audit.C8.F512.atBit k y))
```

### 0683 · [Audit.C8.F512.run_ok](../MCSPAudit/FieldRun.lean#L27)

```lean
∀ (l : List Audit.C8.Inner.Op) (x : Audit.C8.F512.Wide) (k : Nat),
  Audit.C8.F512.atBit k (Audit.C8.F512.runN l x) =
    Audit.C8.Inner.run l (Audit.C8.F512.atBit k x)
```

### 0684 · [Audit.C8.F512.left_ok](../MCSPAudit/FieldRun.lean#L40)

```lean
∀ (l : List Audit.C8.Inner.Op) (x y : Audit.C8.F512.Nine) (t : Fin 5) (k : Nat),
  Audit.C8.F512.atBit k
      (Audit.C8.F512.cut (Audit.C8.F512.runN l (Audit.C8.F512.start x y)) t) =
    Audit.C8.Inner.mix l t (Audit.C8.F512.atBit k x) (Audit.C8.F512.atBit k y)
```

## FieldShift

[Module](../MCSPAudit/FieldShift.lean) · 6 named theorems

### 0685 · [Audit.C8.F512.shift_table](../MCSPAudit/FieldShift.lean#L18)

```lean
∀ (i : Fin 512),
  Audit.C8.F512.advance ↑i = Audit.C8.F512.shift ↑i ∧ Audit.C8.F512.advance ↑i < 512
```

### 0686 · [Audit.C8.F512.split_table](../MCSPAudit/FieldShift.lean#L23)

```lean
∀ (i : Fin 512) (j : Fin 9),
  Audit.C8.F512.bits (↑i) j =
    Audit.C8.add (Audit.C8.scale (↑i &&& 1 != 0) Audit.C8.F512.one)
      (Audit.C8.F512.xt (Audit.C8.F512.bits (↑i / 2))) j
```

### 0687 · [Audit.C8.F512.loop_ok](../MCSPAudit/FieldShift.lean#L27)

```lean
∀ (a b : Nat),
  a < 512 →
    b < 512 →
      Audit.C8.F512.bits (Audit.C8.F512.loop a b) =
        Audit.C8.F512.mul (Audit.C8.F512.bits a) (Audit.C8.F512.bits b)
```

### 0688 · [Audit.C8.F512.loop_bound](../MCSPAudit/FieldShift.lean#L50)

```lean
∀ (a b : Nat), a < 512 → Audit.C8.F512.loop a b < 512
```

### 0689 · [Audit.C8.F512.loop_two](../MCSPAudit/FieldShift.lean#L62)

```lean
∀ (a : Nat), Audit.C8.F512.loop a 2 = Audit.C8.F512.advance a
```

### 0690 · [Audit.C8.F512.loop_product](../MCSPAudit/FieldShift.lean#L66)

```lean
∀ (a b : Fin 512),
  ∃ c,
    ↑c = Audit.C8.F512.loop ↑a ↑b ∧
      Audit.C8.F512.bits ↑c =
        Audit.C8.F512.mul (Audit.C8.F512.bits ↑a) (Audit.C8.F512.bits ↑b)
```
