import SFT.Orbit.OrbitPolyfold
import SFT.Orbit.OrbitCutoff

/-!
# The space of the maps on the punctured disk with an asymptotic orbit cylinder

The setting is that of Fish–Hofer, *Polyfold and SFT Notes II* (arXiv 1808.04939), Definitions 3.5, 3.6.  An element
`(ũ^x, [x̂, ŷ], ũ^y)` of `Z_D` has the component `ũ^x : D_x ∖ {x} → ℝ × ℝᴺ`.  This file gives the space of these components, that is, the space
of the maps near **one free positive puncture**.

* **`EndX D o`**: the maps `v` on the punctured disk such that `v ∘ σ⁺` is of class `H^{3,δ₀}_γ`: `v ∘ σ⁺(s,t) = (Ts + c, γ(kt)) + h(s,t)`,
  `γ` in the class `[γ]`, `h` of class `H^{3,δ₀}` on `ℝ⁺ × S¹`.
* `resX : Z_D → EndX`, `(ũ^x, [x̂, ŷ], ũ^y) ↦ ũ^x`; it is surjective (`resX_surjective`).  `EndX` has the quotient topology and the quotient
  M-polyfold structure **`endXPolyfold D o`** (`isImprinting_resX`, `isImprintedStructure_resX`): no choice enters.
* `fillX : EndX → Z_D`, `v ↦ (v, [x̂₀, ŷ₀], (Ts', γ₀(kt' + m)))`: a global sc-smooth section of `resX` (**`isScSmoothMap_fillX`**).
* **`mem_levelSet_endX`**: the level `m` of `EndX` is the class `H^{3+m,δ_m}_γ`.
* `isScSmoothOn_endX_iff`: a map on an open subset of `EndX` is sc-smooth if and only if its composition with `resX` is.
* `valP_eq_of_orbQ_add_eq`: the constant `c`, the loop `γ₀(k · + m)` and the remainder `h` are determined by `v`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Filter Topology
open scoped ContDiff Manifold
open Polyfold Polyfold.MPolyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck

noncomputable section

namespace SFT

open PointedDisk DiskPair

variable {N : ℕ} {D : DiskPair} {o : WOrbitRN N}

/-! ## 1. The set, and the restriction -/

section Set

variable (D o) in
/-- **The maps on the punctured disk with an asymptotic orbit cylinder**, of class `H^{3,δ₀}_γ`. -/
def EndX : Type := {v : D.X.Punct → Tgt N // ∃ x : D.X.Dec, ∃ γ ∈ o.cls, ∃ c,
  IsOrbitClass o.toEmbeddedOrbit o.δ_pos.le (by norm_num : 2 ≤ 3) (fun p : HalfP => v (sigmaP x p)) γ c}

/-- `(ũ^x, [x̂, ŷ], ũ^y) ↦ ũ^x`. -/
def resX (u : ZD D o) : EndX D o := ⟨u.1.1, by
  obtain ⟨x, y, h⟩ := u.2
  exact ⟨x, h.classX⟩⟩

@[simp] lemma resX_val (u : ZD D o) : (resX u).1 = u.1.1 := rfl

lemma endX_ext (x₀ : D.X.Dec) {v v' : EndX D o} (h : ∀ p : HalfP, v.1 (sigmaP x₀ p) = v'.1 (sigmaP x₀ p)) : v = v' :=
  Subtype.ext (funext fun z => by obtain ⟨p, rfl⟩ := (sigmaP x₀).surjective z; exact h p)

theorem resX_surjective : Surjective (resX : ZD D o → EndX D o) := fun v => by
  obtain ⟨v, x, γ, hγ, c, hc⟩ := v
  let y : D.Y.Dec := Classical.arbitrary _
  let w : D.Y.Punct → Tgt N := fun z => orbitCyl o.T o.k γ 0 ((sigmaN y).symm z).1 ((sigmaN y).symm z).2
  have hw : IsOrbitClass o.toEmbeddedOrbit o.δ_pos.le (by norm_num : 2 ≤ 3) (fun p : HalfN => w (sigmaN y p)) γ 0 := by
    have e : (fun p : HalfN => w (sigmaN y p) - orbitCyl o.T o.k γ 0 p.1 p.2) = 0 := funext fun p => by
      simp only [w, Homeomorph.symm_apply_apply, sub_self]; rfl
    rw [IsOrbitClass, e]; exact zero_mem _
  exact ⟨⟨(v, ang x y, w), x, y, rfl, ⟨γ, hγ, c, hc⟩, ⟨γ, hγ, 0, hw⟩, _, hc.tendsto o.δ_pos 0 tendsto_abs_Ici,
    hw.tendsto o.δ_pos 0 tendsto_abs_Iic⟩, rfl⟩

end Set

/-! ## 2. The parameters of an element -/

section Params

variable {γ₀ : S1 → RN N} (hγ₀ : γ₀ ∈ o.cls) (x₀ : D.X.Dec) (y₀ : D.Y.Dec)

lemma valP_zero' (p : HalfP) : valP (0 : (WeightedOrbit.sc o) 0) p = 0 := by
  have h := valP_add (0 : (WeightedOrbit.sc o) 0) 0 p
  rw [add_zero] at h
  exact left_eq_add.1 h

lemma valN_zero' (p : HalfN) : valN (0 : (WeightedOrbit.sc o) 0) p = 0 := by
  have h := valN_add (0 : (WeightedOrbit.sc o) 0) 0 p
  rw [add_zero] at h
  exact left_eq_add.1 h

/-- **The constant, the loop and the remainder are determined by the map.** -/
lemma valP_eq_of_orbQ_add_eq {γ₁ : S1 → RN N} {c c' : ℝ} {m m' : S1} {w w' : (WeightedOrbit.sc o) 0}
    (h : ∀ p : HalfP, orbQ o γ₀ c m p.1.1 p.2 + valP w p = orbQ o γ₁ c' m' p.1.1 p.2 + valP w' p) :
    c = c' ∧ (∀ t : S1, γ₀ (o.k • t + m) = γ₁ (o.k • t + m')) ∧ valP w = valP w' := by
  have h1 : valP w - valP w' = 0 := by
    refine eq_zero_of_indepV halfPos o.δ_pos (sub_mem (valP_mem (m := 0) w) (valP_mem (m := 0) w')) fun s s' t => ?_
    have e : ∀ p : HalfP, (valP w - valP w') p = orbQ o γ₁ c' m' p.1.1 p.2 - orbQ o γ₀ c m p.1.1 p.2 := fun p => by
      rw [Pi.sub_apply, sub_eq_sub_iff_add_eq_add, add_comm, h p, add_comm]
    rw [e, e]
    simp only [orbQ, Prod.mk_sub_mk, add_sub_add_left_eq_sub]
  have h2 := sub_eq_zero.1 h1
  have h3 : ∀ p : HalfP, orbQ o γ₀ c m p.1.1 p.2 = orbQ o γ₁ c' m' p.1.1 p.2 := fun p => by
    have := h p
    rw [h2] at this
    exact add_right_cancel this
  refine ⟨?_, fun t => ?_, h2⟩
  · have := congrArg Prod.fst (h3 (⟨0, self_mem_Ici⟩, 0))
    simpa [orbQ] using this
  · exact congrArg Prod.snd (h3 (⟨0, self_mem_Ici⟩, t))

variable (o) in
/-- `(h^x, h^y) ↦ (h^x, 0)`. -/
def keepX : ScOperator (WeightedOrbit.sc o) (WeightedOrbit.sc o) :=
  piOp fun i => (pairOp (fstSc _ _) (ScOperator.zeroOp _ _)).comp (projOp _ i)

@[simp] lemma valP_keepX (w : (WeightedOrbit.sc o) 0) (p : HalfP) : valP (keepX o 0 w) p = valP w p := rfl

@[simp] lemma valN_keepX (w : (WeightedOrbit.sc o) 0) (p : HalfN) : valN (keepX o 0 w) p = 0 :=
  crd_ext fun i => by
    rw [valN, crd_ofCrd, crd_zero]
    exact fnC_zeroN p

variable (o) in
/-- `(c^x, c^y, m, ϑ, h^x, h^y) ↦ (c^x, 0, m, 0, h^x, 0)`. -/
def fillPar (p : (zdSc o) 0) : (zdSc o) 0 := ((p.1.1, 0, p.1.2.2.1, 0), keepX o 0 p.2)

lemma isScSmoothMap_fillPar : (scPolyfold (zdSc o)).IsScSmoothMap (scPolyfold (zdSc o)) (fillPar o) := by
  refine isScSmoothOn_sc_pair ?_ (IsScSmoothOn.comp (isScSmoothMap_op (keepX o)) isScSmoothMap_sc_snd (mapsTo_univ _ _))
  have h : ContDiffOn ℝ ∞ (fun p : W4 => ((p.1, 0, p.2.2.1, 0) : W4)) univ :=
    (contDiff_fst.prodMk (contDiff_const.prodMk ((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).prodMk contDiff_const))).contDiffOn
  exact IsScSmoothOn.comp (isScSmoothOn_const_const isOpen_univ h) isScSmoothMap_sc_fst (mapsTo_univ _ _)

lemma resX_zdLift (p : (zdSc o) 0) (q : HalfP) : (resX (zdLift hγ₀ x₀ y₀ p)).1 (sigmaP x₀ q) =
    orbQ o γ₀ p.1.1 (p.1.2.2.1 : S1) q.1.1 q.2 + valP p.2 q := zdLift_fst hγ₀ x₀ y₀ p q

lemma resX_fillPar (p : (zdSc o) 0) : resX (zdLift hγ₀ x₀ y₀ (fillPar o p)) = resX (zdLift hγ₀ x₀ y₀ p) :=
  endX_ext x₀ fun q => by rw [resX_zdLift, resX_zdLift]; rfl

/-- The completion depends on the component `ũ^x` only. -/
lemma zdLift_fillPar_eq {p p' : (zdSc o) 0} (h : resX (zdLift hγ₀ x₀ y₀ p) = resX (zdLift hγ₀ x₀ y₀ p')) :
    zdLift hγ₀ x₀ y₀ (fillPar o p) = zdLift hγ₀ x₀ y₀ (fillPar o p') := by
  have h1 := valP_eq_of_orbQ_add_eq (γ₀ := γ₀) (γ₁ := γ₀) (c := p.1.1) (c' := p'.1.1) (m := (p.1.2.2.1 : S1)) (m' := (p'.1.2.2.1 : S1))
    (w := p.2) (w' := p'.2) fun q => by
    rw [← resX_zdLift hγ₀ x₀ y₀, ← resX_zdLift hγ₀ x₀ y₀, h]
  refine zd_ext x₀ y₀ (fun q => ?_) rfl fun q => ?_
  · have := congrFun (congrArg Subtype.val ((resX_fillPar hγ₀ x₀ y₀ p).trans (h.trans (resX_fillPar hγ₀ x₀ y₀ p').symm))) (sigmaP x₀ q)
    exact this
  · rw [zdLift_snd, zdLift_snd]
    simp only [fillPar, valN_keepX, add_zero, AddCircle.coe_zero, smul_zero, h1.2.1 q.2]

/-- **The completion** `v ↦ (v, [x̂₀, ŷ₀], (Ts', γ₀(kt' + m)))` of a map on the punctured disk to an element of `Z_D`. -/
def fillX (v : EndX D o) : ZD D o :=
  zdLift hγ₀ x₀ y₀ (fillPar o (surjInv (resX_surjective.comp (zdLift_surjective (D := D) hγ₀ x₀ y₀)) v))

/-- `fillX ∘ resX` in the parameters. -/
theorem fillX_resX_zdLift (p : (zdSc o) 0) : fillX hγ₀ x₀ y₀ (resX (zdLift hγ₀ x₀ y₀ p)) = zdLift hγ₀ x₀ y₀ (fillPar o p) :=
  zdLift_fillPar_eq hγ₀ x₀ y₀ (surjInv_eq (resX_surjective.comp (zdLift_surjective (D := D) hγ₀ x₀ y₀)) _)

@[simp] theorem resX_fillX (v : EndX D o) : resX (fillX hγ₀ x₀ y₀ v) = v :=
  (resX_fillPar hγ₀ x₀ y₀ _).trans (surjInv_eq (resX_surjective.comp (zdLift_surjective (D := D) hγ₀ x₀ y₀)) v)

/-- Every element has the form `(Ts + c, γ₀(kt + m)) + h(s,t)`. -/
lemma exists_endX_eq (v : EndX D o) : ∃ p : (zdSc o) 0, resX (zdLift hγ₀ x₀ y₀ p) = v :=
  (resX_surjective.comp (zdLift_surjective (D := D) hγ₀ x₀ y₀)) v

/-- `fillX ∘ resX` is sc-smooth. -/
theorem isScSmoothMap_fillX_resX : (zdPolyfold D o).IsScSmoothMap (zdPolyfold D o) (fillX hγ₀ x₀ y₀ ∘ resX) := by
  refine IsScSmoothOn.of_locally isOpen_univ fun u _ => ?_
  obtain ⟨U, κ, hu, hκ, h⟩ := exists_zdLift_section hγ₀ x₀ y₀ u
  refine ⟨U, hκ.isOpen, hu, subset_univ _, (IsScSmoothOn.comp (IsScSmoothOn.comp (isScSmoothMap_zdLift hγ₀ x₀ y₀) isScSmoothMap_fillPar
    (mapsTo_univ _ _)) hκ (mapsTo_univ _ _)).congr fun z hz => ?_⟩
  change _ = fillX hγ₀ x₀ y₀ (resX z)
  conv_rhs => rw [← h z hz]
  exact (fillX_resX_zdLift hγ₀ x₀ y₀ _).symm

end Params

/-! ## 3. The structure -/

section Structure

/-- The quotient topology of `ũ ↦ ũ^x`. -/
instance : TopologicalSpace (EndX D o) := TopologicalSpace.coinduced resX inferInstance

lemma isQuotientMap_resX : IsQuotientMap (resX : ZD D o → EndX D o) := ⟨⟨rfl⟩, resX_surjective⟩

lemma continuous_resX : Continuous (resX : ZD D o → EndX D o) := isQuotientMap_resX.continuous

lemma continuous_fillX {γ₀ : S1 → RN N} (hγ₀ : γ₀ ∈ o.cls) (x₀ : D.X.Dec) (y₀ : D.Y.Dec) : Continuous (fillX hγ₀ x₀ y₀) :=
  isQuotientMap_resX.continuous_iff.2 (continuousOn_univ.1 (isScSmoothMap_fillX_resX hγ₀ x₀ y₀).continuousOn)

instance : TopologicalSpace.MetrizableSpace (EndX D o) :=
  (LeftInverse.isEmbedding (resX_fillX o.nonempty_cls.some_mem (Classical.arbitrary D.X.Dec) (Classical.arbitrary D.Y.Dec))
    continuous_resX (continuous_fillX _ _ _)).metrizableSpace

theorem isImprinting_resX : IsImprinting (zdPolyfold D o) (resX : ZD D o → EndX D o) :=
  isImprinting_coinduced resX_surjective inferInstance fun _ =>
    ⟨univ, fillX o.nonempty_cls.some_mem (Classical.arbitrary _) (Classical.arbitrary _), mem_univ _, isOpen_univ,
      fun v _ => resX_fillX _ _ _ v, isScSmoothMap_fillX_resX _ _ _⟩

instance : ParacompactSpace (EndX D o) := isImprinting_resX.paracompactSpace

variable (D o) in
/-- **The M-polyfold of the maps near a free puncture**, with the structure imprinted by `resX : Z_D → EndX`. -/
def endXPolyfold : MPolyfold (EndX D o) := (isImprinting_resX (D := D) (o := o)).toMPolyfold

theorem isImprintedStructure_resX : IsImprintedStructure (zdPolyfold D o) resX (endXPolyfold D o) :=
  isImprinting_resX.isImprintedStructure

theorem isScSmoothMap_resX : (zdPolyfold D o).IsScSmoothMap (endXPolyfold D o) resX := isImprintedStructure_resX.isScSmoothMap

variable {Z : Type*} [TopologicalSpace Z] [T2Space Z] [ParacompactSpace Z] {S : MPolyfold Z}

/-- **Maps out of `EndX`.** -/
theorem isScSmoothOn_endX_iff {g : EndX D o → Z} {W : Set (EndX D o)} (hW : IsOpen W) :
    (endXPolyfold D o).IsScSmoothOn S g W ↔ (zdPolyfold D o).IsScSmoothOn S (g ∘ resX) (resX ⁻¹' W) :=
  isImprintedStructure_resX.isScSmoothOn_iff hW

/-- **The completion is a global sc-smooth section of `resX`.** -/
theorem isScSmoothMap_fillX {γ₀ : S1 → RN N} (hγ₀ : γ₀ ∈ o.cls) (x₀ : D.X.Dec) (y₀ : D.Y.Dec) :
    (endXPolyfold D o).IsScSmoothMap (zdPolyfold D o) (fillX hγ₀ x₀ y₀) :=
  (isScSmoothOn_endX_iff isOpen_univ).2 (isScSmoothMap_fillX_resX hγ₀ x₀ y₀)

/-- **The levels of `EndX`**: the level `m` is the class `H^{3+m,δ_m}_γ`. -/
theorem mem_levelSet_endX (v : EndX D o) (m : ℕ) : v ∈ (endXPolyfold D o).levelSet m ↔ ∃ x : D.X.Dec, ∃ γ ∈ o.cls, ∃ c,
    IsOrbitClass o.toEmbeddedOrbit (δ_nonneg o.δ o.δ_pos.le o.δ_mono m) (two_le_three_add m) (fun p : HalfP => v.1 (sigmaP x p)) γ c := by
  obtain ⟨γ₀, hγ₀⟩ := o.nonempty_cls
  let y₀ : D.Y.Dec := Classical.arbitrary _
  constructor
  · intro h
    have h1 := (isScSmoothMap_fillX hγ₀ (Classical.arbitrary _) y₀).mapsTo_levelSet m h
    obtain ⟨x, y, h2⟩ := (mem_levelSet_zd _ m).1 h1
    obtain ⟨γ, hγ, c, h3⟩ := h2.classX
    have e : (fillX hγ₀ (Classical.arbitrary _) y₀ v).1.1 = v.1 := congrArg Subtype.val (resX_fillX hγ₀ (Classical.arbitrary _) y₀ v)
    rw [e] at h3
    exact ⟨x, γ, hγ, c, h3⟩
  · rintro ⟨x, γ, hγ, c, hc⟩
    let w : D.Y.Punct → Tgt N := fun z => orbitCyl o.T o.k γ 0 ((sigmaN y₀).symm z).1 ((sigmaN y₀).symm z).2
    have hw0 : (fun p : HalfN => w (sigmaN y₀ p) - orbitCyl o.T o.k γ 0 p.1 p.2) = 0 := funext fun p => by
      simp only [w, Homeomorph.symm_apply_apply, sub_self]; rfl
    have hw : IsOrbitClass o.toEmbeddedOrbit (δ_nonneg o.δ o.δ_pos.le o.δ_mono m) (two_le_three_add m)
        (fun p : HalfN => w (sigmaN y₀ p)) γ 0 := by
      rw [IsOrbitClass, hw0]; exact zero_mem _
    have hpos : 0 < o.δ m := o.δ_pos.trans_le (o.δ_mono.monotone (Nat.zero_le m))
    have hc0 : IsOrbitClass o.toEmbeddedOrbit o.δ_pos.le (by norm_num : 2 ≤ 3) (fun p : HalfP => v.1 (sigmaP x p)) γ c := fun i =>
      halfMaps_mono halfPos (δ_nonneg o.δ o.δ_pos.le o.δ_mono m) (two_le_three_add m) (Nat.le_add_right 3 m)
        (o.δ_mono.monotone (Nat.zero_le m)) (hc i)
    have hw00 : IsOrbitClass o.toEmbeddedOrbit o.δ_pos.le (by norm_num : 2 ≤ 3) (fun p : HalfN => w (sigmaN y₀ p)) γ 0 := by
      rw [IsOrbitClass, hw0]; exact zero_mem _
    let u : ZD D o := ⟨(v.1, ang x y₀, w), x, y₀, rfl, ⟨γ, hγ, c, hc0⟩, ⟨γ, hγ, 0, hw00⟩, _, hc0.tendsto o.δ_pos 0 tendsto_abs_Ici,
      hw00.tendsto o.δ_pos 0 tendsto_abs_Iic⟩
    have hZ : IsZD o.toEmbeddedOrbit (δ_nonneg o.δ o.δ_pos.le o.δ_mono m) (two_le_three_add m) (v.1, ang x y₀, w) :=
      ⟨x, y₀, rfl, ⟨γ, hγ, c, hc⟩, ⟨γ, hγ, 0, hw⟩, _, hc.tendsto hpos 0 tendsto_abs_Ici, hw.tendsto hpos 0 tendsto_abs_Iic⟩
    exact isScSmoothMap_resX.mapsTo_levelSet m ((mem_levelSet_zd u m).2 hZ)

end Structure

end SFT
