import GWMemoir.NTLinPart

/-!
# The sections on one component of a tree chart, cut off above the height `22/25`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102) and
Proposition 4.23 (p. 118), for genus `0`, `Q = ℙ¹ = S²`, at a normalized centre
`c : NTCentre T` on a tree of round spheres; the analogue of `GWMemoir.P1NCBOp` (`p1ncbRSB`,
the section `(1 − χ₄) η` on the main sphere) for the components of a tree.

On the forms, the part of the section on a component `v` carries the multiplier
`1 − Σ_{ends at v} χ₄²` (`GWMemoir.ntRFB`), which vanishes above the height `43/50` from the
nodal points of `v`.  To read the section there by the section of one sphere, the section `η` is
cut off by a multiplier `μ` equal to `1` below the height `22/25` and `0` above `23/25`, so that
`μ η = η` near every point where `1 − Σ χ₄² ≠ 0`, and `μ η = 0` on the discs of scale `1` at the
nodal points of `v` (heights `≥ 31/33` on `discD`).

## Main results

* `ntFiMul T v = 1 − Σ_{ends at v} χ₅`, `χ₅` the cut-off in the height with transition
  `[22/25, 23/25]`; `ntFiMul_smooth`, **`ntFiMul_disc`** (it vanishes on the discs of scale `1`
  at the nodal points of `v`), **`ntFiMul_eventually_one`** (it is `1` near every point of `v`
  where `1 − Σ χ₄² ≠ 0`).
* For a smooth `μ` vanishing on the discs of scale `1` at the nodal points of `v`:
  `ntFiSec T v μ η = μ η` read on `S²`, `ntFiSec_cont`;
  `ntFiRB`: `x ↦ μ x` on the discs of `A` centred on `v`, `0` on the discs at the nodal points,
  from the blocks of `A` to those of the atlas of the component; **`ntFiRB_rep`**,
  **`ntFiRB_mem`**, and `ntFiR` on an sc-subspace of the section space of `A`, into
  `H^{3,δ₀}_c(S², (c.u v)*TS²)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The multiplier -/

section Mul

variable {m : ℕ} (T : SphTree m)

/-- **`1 − Σ_{ends at v} χ₅`** on the tree, `χ₅` the cut-off with transition `[22/25, 23/25]`. -/
def ntFiMul (v : Fin (T.k + 1)) : T.X.S → ℝ := fun y =>
  1 - ∑ b : Bool, ntEndW T v b * ntCut T (22 / 25) (23 / 25) (v, b) y

/-- `1 − Σ_{ends at v} χ₅`, read on `S²`. -/
def ntFiMulS (v : Fin (T.k + 1)) (z : S2) : ℝ :=
  1 - ∑ b : Bool, ntEndW T v b * ntCutS (22 / 25) (23 / 25) b z

variable {T}

theorem ntFiMul_smooth (v : Fin (T.k + 1)) : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ (ntFiMul T v) :=
  contMDiff_const.sub (contMDiff_finsetSum fun _ _ =>
    contMDiff_const.mul (contMDiff_ntCut _ _ _))

lemma ntFiMul_comp (v : Fin (T.k + 1)) (z : S2) :
    ntFiMul T v (NTSph.comp T.k v z) = ntFiMulS T v z := by
  simp [ntFiMul, ntFiMulS, ntCut_comp]

lemma continuous_ntFiMulS (v : Fin (T.k + 1)) : Continuous (ntFiMulS T v) :=
  continuous_const.sub (continuous_finsetSum _ fun b _ =>
    continuous_const.mul (contMDiff_ntCutS _ _ b).continuous)

/-- Above the height `23/25` from `±e₂`, the cut-off `χ₅` at `±e₂` is `1` and the one at the
opposite point is `0`. -/
lemma ntFiMulS_of_ht {v : Fin (T.k + 1)} {b : Bool} (hb : ntIsEnd T v b) {z : S2}
    (hz : 23 / 25 ≤ ntHt b z) : ntFiMulS T v z = 0 := by
  have h1 : ntCutS (22 / 25) (23 / 25) b z = 1 := ntCutS_one (by norm_num) hz
  have h2 : ntCutS (22 / 25) (23 / 25) (!b) z = 0 := by
    have h : ntHt (!b) z = -ntHt b z := by cases b <;> simp
    unfold ntCutS
    exact Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by rw [h]; linarith) (by norm_num))
  unfold ntFiMulS
  rw [Fintype.sum_bool]
  cases b
  · simp only [Bool.not_false] at h2
    simp [ntEndW, hb, h1, h2]
  · simp only [Bool.not_true] at h2
    simp [ntEndW, hb, h1, h2]

/-- On the disc `discD` of scale `1` at `±e₂` the height from `±e₂` is at least `23/25`. -/
lemma ntFi_ht_disc (b : Bool) {p : ℝ × ℝ} (hp : p ∈ discD) :
    23 / 25 ≤ ntHt b (sphere3.discPt (ntSignPt b) 1 p) := by
  rw [ntHt_discPt, le_div_iff₀ (by positivity)]
  simp only [discD, mem_ofPred_eq] at hp
  nlinarith [sq_nonneg p.1, sq_nonneg (p.2 - 1 / 2)]

/-- **The multiplier vanishes on the discs of scale `1` at the nodal points of `v`.** -/
theorem ntFiMul_disc {v : Fin (T.k + 1)} {b : Bool} (hb : ntIsEnd T v b) {p : ℝ × ℝ}
    (hp : p ∈ discD) : ntFiMul T v (NTSph.comp T.k v (sphere3.discPt (ntSignPt b) 1 p)) = 0 := by
  exact (ntFiMul_comp v _).trans (ntFiMulS_of_ht hb (ntFi_ht_disc b hp))

/-- **The multiplier is `1` near every point of `v` where `1 − Σ χ₄² ≠ 0`.** -/
theorem ntFiMul_eventually_one {v : Fin (T.k + 1)} {z : S2}
    (hz : ntCompMulSq T v (NTSph.comp T.k v z) ≠ 0) :
    ∀ᶠ z' in 𝓝 z, ntFiMulS T v z' = 1 := by
  have hlt : ∀ b : Bool, ntIsEnd T v b → ntHt b z < 43 / 50 := fun b hb => by
    by_contra h
    exact hz (by rw [ntCompMulSq_comp, ntCompChiSq_of_ht hb (not_lt.1 h), sub_self])
  have hev : ∀ b : Bool, ∀ᶠ z' in 𝓝 z, ntEndW T v b * ntCutS (22 / 25) (23 / 25) b z' = 0 :=
    fun b => by
      by_cases hb : ntIsEnd T v b
      · have ho : IsOpen {z' : S2 | ntHt b z' < 43 / 50} :=
          isOpen_lt (contMDiff_ntHt b).continuous continuous_const
        filter_upwards [ho.mem_nhds (hlt b hb)] with z' hz'
        have hz'' : ntHt b z' < 43 / 50 := hz'
        have h0 : ntCutS (22 / 25) (23 / 25) b z' = 0 := by
          unfold ntCutS
          exact Real.smoothTransition.zero_of_nonpos
            (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))
        rw [h0, mul_zero]
      · exact Eventually.of_forall fun z' => by simp [ntEndW, hb]
  filter_upwards [hev true, hev false] with z' h1 h2
  unfold ntFiMulS
  rw [Fintype.sum_bool, h1, h2]
  norm_num

end Mul

/-! ## 2. The cut-off section on a component -/

section Sec

variable {m : ℕ} {T : SphTree m} (c : NTCentre T)

/-- **`μ η` read on the component `v`**, a section along `c.u v`. -/
def ntFiSec (T : SphTree m) (v : Fin (T.k + 1)) (μ : T.X.S → ℝ) (η : Section E2 T.X) :
    Section E2 sphere3 :=
  fun z => μ (NTSph.comp T.k v z) • η (NTSph.comp T.k v z)

/-- `μ η` is continuous along `c.u v` when `η` is continuous along `c.fold`. -/
theorem ntFiSec_cont (v : Fin (T.k + 1)) {μ : T.X.S → ℝ} (hμ : Continuous μ)
    {η : Section E2 T.X} (hc : IsContSection c.fold η) :
    IsContSection (c.u v) (ntFiSec T v μ η) := fun (x : S2) => by
  have h1 : ContinuousAt (fun y : S2 => tangentCoordChange 𝓘(ℝ, E2)
      (c.fold (NTSph.comp T.k v y)) (c.fold (NTSph.comp T.k v x))
      (c.fold (NTSph.comp T.k v y)) (η (NTSph.comp T.k v y))) x :=
    (hc (NTSph.comp T.k v x)).comp (f := NTSph.comp T.k v)
      (NTSph.continuous_comp T.k v).continuousAt
  have h2 : ContinuousAt (fun y : S2 => μ (NTSph.comp T.k v y)) x :=
    (hμ.comp (NTSph.continuous_comp T.k v)).continuousAt
  refine (h2.smul h1).congr (Eventually.of_forall fun y => ?_)
  change μ (NTSph.comp T.k v y) • tangentCoordChange 𝓘(ℝ, E2) (c.fold (NTSph.comp T.k v y))
      (c.fold (NTSph.comp T.k v x)) (c.fold (NTSph.comp T.k v y)) (η (NTSph.comp T.k v y)) =
    tangentCoordChange 𝓘(ℝ, E2) (c.u v y) (c.u v x) (c.u v y)
      (μ (NTSph.comp T.k v y) • η (NTSph.comp T.k v y))
  rw [c.fold_comp_apply, c.fold_comp_apply, map_smul]

/-- The representative of `μ η` on the component, from that of `η` on the tree. -/
lemma ntFiSec_core (v : Fin (T.k + 1)) (μ : T.X.S → ℝ) (η : Section E2 T.X) (z w : S2)
    (k : Fin (Module.finrank ℝ E2)) (p : ℝ × ℝ) :
    chiP p * μ (NTSph.comp T.k v w) *
        (discCut p * crd k (tangentCoordChange 𝓘(ℝ, E2) (c.fold (NTSph.comp T.k v w))
          (c.fold (NTSph.comp T.k v z)) (c.fold (NTSph.comp T.k v w))
          (η (NTSph.comp T.k v w)))) =
      discCut p * crd k (tangentCoordChange 𝓘(ℝ, E2) (c.u v w) (c.u v z) (c.u v w)
        (μ (NTSph.comp T.k v w) • η (NTSph.comp T.k v w))) := by
  rw [c.fold_comp_apply, c.fold_comp_apply, map_smul, map_smul, smul_eq_mul]
  have h := p1ncb_discCut_chiP p
  linear_combination μ (NTSph.comp T.k v w) * crd k (tangentCoordChange 𝓘(ℝ, E2) (c.u v w)
    (c.u v z) (c.u v w) (η (NTSph.comp T.k v w))) * h

end Sec

/-! ## 3. The transfer of the sections -/

section Tr

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} {A : SectionAtlas (E := E2) T.X c.fold}
  (hA : ∀ j, A.hol j = T.nodeChart (A.node j)) (hs0 : ∀ j, 1 ≤ A.s0 j) (hcap : NTNodeDiscs c)
  (v : Fin (T.k + 1)) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {μ : T.X.S → ℝ} (hμs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ μ)
  (hμ : ∀ b, ntIsEnd T v b → ∀ p ∈ discD,
    μ (NTSph.comp T.k v (sphere3.discPt (ntSignPt b) 1 p)) = 0)

local notation "CA" => ntCompAtlas hA hs0 hcap v
local notation "r2" => Module.finrank ℝ E2

/-- Multiplication by `μ` on the disc blocks of `A`. -/
def ntFiMS : ScOperator (blocks A δ h0 hmono) (blocks A δ h0 hmono) :=
  p1ncbMulS δ h0 hmono (fun i => contDiff_p1ncbC (A := A) T.chartsOnto hμs i)
    (fun i => tsupport_p1ncbC (A := A) _ i)

/-- **`x ↦ μ x`** on the discs of the component `v` coming from discs of `A`, `0` on the discs
at the nodal points, from the blocks of `A` to the blocks of the atlas of `v`. -/
def ntFiRB : ScOperator (blocks A δ h0 hmono) (blocks CA δ h0 hmono) :=
  ((p1ncbPull (Neck.scCyl δ h0 hmono) (ntIxR A v)).prodMap (ScOperator.zero _ _)).comp
    (ntFiMS δ h0 hmono hμs)

lemma ntFiRB_inl (x : (blocks A δ h0 hmono) 0) {n : Fin (CA).nd}
    {i : {i : Fin A.nd // (NTSph.proj T.k (A.center i)).1 = v}}
    (ho : (ntCompEquiv A v).symm n = Sum.inl i) (k : Fin r2) :
    (ntFiRB hA hs0 hcap v δ h0 hmono hμs 0 x).1 (n, k) =
      (ntFiMS δ h0 hmono hμs 0 x).1 (i.1, k) :=
  (congrFun (p1ncb_prod_comp_fst _ _ (ntFiMS δ h0 hmono hμs) 0 x) (n, k)).trans
    (p1ncbPull_some _ (ntIxR_inl v ho k) 0 _)

lemma ntFiRB_inr (x : (blocks A δ h0 hmono) 0) {n : Fin (CA).nd}
    {b : {b : Bool // ntIsEnd T v b}} (ho : (ntCompEquiv A v).symm n = Sum.inr b)
    (k : Fin r2) : (ntFiRB hA hs0 hcap v δ h0 hmono hμs 0 x).1 (n, k) = 0 :=
  (congrFun (p1ncb_prod_comp_fst _ _ (ntFiMS δ h0 hmono hμs) 0 x) (n, k)).trans
    (p1ncbPull_none _ (ntIxR_inr v ho k) 0 _)

include hμ in
/-- **The transfer on the representatives**: it maps the representatives of `η` along `c.fold`
to those of `μ η` along `c.u v`. -/
theorem ntFiRB_rep {η : Section E2 T.X} {x : (blocks A δ h0 hmono) 0}
    (hr : IsRep (A := A) (δ := δ) (h0 := h0) (hmono := hmono) η x) :
    IsRep (A := CA) (δ := δ) (h0 := h0) (hmono := hmono) (ntFiSec T v μ η)
      (ntFiRB hA hs0 hcap v δ h0 hmono hμs 0 x) := by
  refine ⟨fun n k => ?_, fun j => j.elim0⟩
  rcases ho : (ntCompEquiv A v).symm n with i | b
  · have e : discBlock (A := CA) (ntFiRB hA hs0 hcap v δ h0 hmono hμs 0 x) n k =
        (ntFiMS δ h0 hmono hμs 0 x).1 (i.1, k) := ntFiRB_inl hA hs0 hcap v δ h0 hmono hμs x ho k
    rw [e]
    filter_upwards [coeFn_p1ncbMulS δ h0 hmono
      (fun i => contDiff_p1ncbC (A := A) T.chartsOnto hμs i)
      (fun i => tsupport_p1ncbC (A := A) _ i) x i.1 k, hr.1 i.1 k] with p hp1 hp2
    refine hp1.trans ?_
    change p1ncbC A μ i.1 p * H.val (discBlock (A := A) x i.1 k) p = _
    rw [hp2]
    have e1 : p1ncbC A μ i.1 p * discRep A i.1 k η p =
        chiP p * μ (NTSph.comp T.k v (sphere3.discPt (ntCompCen (Sum.inl i))
          (ntCompSc (Sum.inl i)) p)) *
        (discCut p * crd k (tangentCoordChange 𝓘(ℝ, E2)
          (c.fold (NTSph.comp T.k v (sphere3.discPt (ntCompCen (Sum.inl i))
            (ntCompSc (Sum.inl i)) p)))
          (c.fold (NTSph.comp T.k v (ntCompCen (Sum.inl i))))
          (c.fold (NTSph.comp T.k v (sphere3.discPt (ntCompCen (Sum.inl i))
            (ntCompSc (Sum.inl i)) p)))
          (η (NTSph.comp T.k v (sphere3.discPt (ntCompCen (Sum.inl i))
            (ntCompSc (Sum.inl i)) p))))) := by
      unfold p1ncbC discRep
      rw [ntDiscPt_inl i, ← ntCompCen_inl i]
    have e2 : discRep (CA) n k (ntFiSec T v μ η) p =
        discCut p * crd k (tangentCoordChange 𝓘(ℝ, E2)
          (c.u v (sphere3.discPt (ntCompCen (Sum.inl i)) (ntCompSc (Sum.inl i)) p))
          (c.u v (ntCompCen (Sum.inl i)))
          (c.u v (sphere3.discPt (ntCompCen (Sum.inl i)) (ntCompSc (Sum.inl i)) p))
          (ntFiSec T v μ η (sphere3.discPt (ntCompCen (Sum.inl i))
            (ntCompSc (Sum.inl i)) p))) := by
      unfold discRep
      rw [ntCompAtlas_center, ntCompAtlas_ε, ho]
    rw [e1, e2]
    exact ntFiSec_core c v μ η _ _ k p
  · have e : discBlock (A := CA) (ntFiRB hA hs0 hcap v δ h0 hmono hμs 0 x) n k = 0 :=
      ntFiRB_inr hA hs0 hcap v δ h0 hmono hμs x ho k
    rw [e]
    refine val_zero_ae.trans (EventuallyEq.of_eq (funext fun p => ?_))
    have e2 : discRep (CA) n k (ntFiSec T v μ η) p =
        discCut p * crd k (tangentCoordChange 𝓘(ℝ, E2)
          (c.u v (sphere3.discPt (ntSignPt b.1) 1 p)) (c.u v (ntSignPt b.1))
          (c.u v (sphere3.discPt (ntSignPt b.1) 1 p))
          (μ (NTSph.comp T.k v (sphere3.discPt (ntSignPt b.1) 1 p)) •
            η (NTSph.comp T.k v (sphere3.discPt (ntSignPt b.1) 1 p)))) := by
      unfold discRep
      rw [ntCompAtlas_center, ntCompAtlas_ε, ho]
      rfl
    rw [e2]
    by_cases hp : discCut p = 0
    · rw [hp, zero_mul]; rfl
    · rw [hμ b.1 b.2 p (discD_of_discCut_ne hp), zero_smul, map_zero, map_zero, mul_zero]
      rfl

include hμ in
/-- **The transfer maps the section space of `A` into the section space of the component.** -/
theorem ntFiRB_mem {x : (blocks A δ h0 hmono) 0} (hx : x ∈ sectionSpace A δ h0 hmono) :
    ntFiRB hA hs0 hcap v δ h0 hmono hμs 0 x ∈ sectionSpace (CA) δ h0 hmono := by
  have hmap : MapsTo (ntFiRB hA hs0 hcap v δ h0 hmono hμs 0)
      (sectionsSub A δ h0 hmono : Set ((blocks A δ h0 hmono) 0))
      (sectionsSub (CA) δ h0 hmono : Set ((blocks (CA) δ h0 hmono) 0)) := by
    rintro y ⟨η, hc, -, hr⟩
    exact ⟨ntFiSec T v μ η, ntFiSec_cont c v hμs.continuous hc,
      fun _ _ hxy => absurd hxy (notMem_empty _),
      ntFiRB_rep hA hs0 hcap v δ h0 hmono hμs hμ hr⟩
  have hx' : x ∈ closure (sectionsSub A δ h0 hmono : Set ((blocks A δ h0 hmono) 0)) := by
    rw [← Submodule.topologicalClosure_coe]; exact hx
  have := map_mem_closure (ntFiRB hA hs0 hcap v δ h0 hmono hμs 0).continuous hx' hmap
  rw [← Submodule.topologicalClosure_coe] at this
  exact this

variable (hD : DiscsInCharts A)

local notation "SB" => S2Q.qSecSc (c.contMDiff_u v) (ntCompAtlas_discsInCharts hA hs0 hcap v hD)
  δ h0 hmono

/-- **`η ↦ μ η`** on an sc-subspace `B` of the section space of `A`, into
`H^{3,δ₀}_c(S², (c.u v)*TS²)` for the atlas of the component. -/
def ntFiR {B : Submodule ℝ ((blocks A δ h0 hmono) 0)} (hB : (blocks A δ h0 hmono).IsScSubspace B)
    (hBA : B ≤ sectionSpace A δ h0 hmono) : ScOperator ((blocks A δ h0 hmono).ofSubspace hB) SB :=
  (ntFiRB hA hs0 hcap v δ h0 hmono hμs).restrict hB
    (sectionsDense_of_discsInCharts rfl sphere3_chartsOnto (c.contMDiff_u v) (CA)
      (ntCompAtlas_discsInCharts hA hs0 hcap v hD) δ h0 hmono)
    fun _ hx => ntFiRB_mem hA hs0 hcap v δ h0 hmono hμs hμ (hBA hx)

lemma ntFiR_coe {B : Submodule ℝ ((blocks A δ h0 hmono) 0)}
    (hB : (blocks A δ h0 hmono).IsScSubspace B) (hBA : B ≤ sectionSpace A δ h0 hmono)
    (x : ((blocks A δ h0 hmono).ofSubspace hB) 0) :
    (ntFiR hA hs0 hcap v δ h0 hmono hμs hμ hD hB hBA 0 x).1 =
      ntFiRB hA hs0 hcap v δ h0 hmono hμs 0 x.1 :=
  rfl

end Tr

end GWMemoir
