import SFT.Orientation.FillPoints

/-!
# The data of the filler at all smooth points of the model near a building

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Definition 3.1.7, Definition 2.6.6 and §12.5; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3.

At a smooth point `p` of the model with `f(p) ≠ 0` the linearization of the section is the one of `f - s` for a local sc⁺-section `s` with `s(p) = f(p)`. Here `s` is `s_p(q) = Γ(r(q)) f(p)`, where `Γ` is the projection onto the fibres and `r` the retraction. It depends on `r(q)` only, hence `f - s_p` is the filled section of `f - s_p` on the model.

* `ScFibMap.isScPlus_apply`: `u ↦ A(u) η` is an sc⁺-map for a strong bundle map `A` and a smooth `η`.
* `RetractBundle.shiftSec`, `RetractBundle.isScPlus_shiftSec`: the section `s_p` in coordinates centred at `c`.
* `isFredholm_scDeriv_sub`: an sc⁺-section does not change the Fredholm property of the linearization at a smooth point.
* **`IsFilledSection.exists_near_shift`**: the statement of `IsFilledSection.exists_near` for all smooth points of the model near the building, with the differences `f(p + v) - f(p)`.
* **`IsFilledSection.exists_fillData_near_shift`**: the linearization of `f - s_p` at `p` has the data `FillData`, with the projections `Dr(p)` and the projection onto the fibre at `p`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open GWMemoir.Neck
open SFT.Fredholm (Ambient OrbitChart k_ne_zero)

local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

/-! ## 1. The sc⁺-section through a value -/

namespace SFT

variable {E F F' : ScBanach}

/-- An sc-smooth map takes smooth points to smooth points. -/
theorem _root_.Polyfold.IsScSmooth.mem_smooth {U : Set (E 0)} {f : E 0 → F 0} (hf : IsScSmooth U f) {x : E 0} (hx : x ∈ U) (hs : x ∈ E.smooth) : f x ∈ F.smooth :=
  F.mem_smooth_iff.2 fun m => by
    obtain ⟨y, rfl⟩ := E.mem_smooth_iff.1 hs m
    exact hf.isSc1.isSc0.mem_range m y hx

/-- **`u ↦ A(u) η` is an sc⁺-map** for a strong bundle map `A` and a smooth vector `η`. -/
theorem ScFibMap.isScPlus_apply {C G : Set (E 0)} (hG : IsRelOpenInQuadrant E C G) {A : E 0 → F 0 →L[ℝ] F' 0} (hA : ScFibMap G A) {η : F 0} (hη : η ∈ F.smooth) : IsScPlus G fun u => A u η := by
  obtain ⟨A₁, a1, a2⟩ := hA.one
  obtain ⟨η₁, rfl⟩ := F.mem_smooth_iff.1 hη 1
  have h1 : (η₁ : F.shift 0) ∈ F.shift.smooth := F.shift.mem_smooth_iff.2 fun m => by
    obtain ⟨y, hy⟩ := F.mem_smooth_iff.1 hη (m + 1)
    exact ⟨y, F.toBase_injective 1 ((F.shift_toBase m y).symm.trans hy)⟩
  have h2 : IsScSmooth (E := E) (F := E.prod F.shift) G (scPair (E := E) (F := E) (G := F.shift) id fun _ => η₁) := (isScSmooth_id hG.isScDomain).scPair hG.isScDomain (isScSmooth_const_of_mem_smooth hG.isScDomain h1)
  exact (IsScPlus.iff_exists hG.isScDomain).2 ⟨fun u => A₁ (u, η₁), IsScSmooth.comp hG.isScDomain (hG.prod_univ F.shift).isScDomain a1 h2 fun u hu => ⟨hu, mem_univ _⟩, fun u hu => a2 u hu η₁⟩

/-- **An sc⁺-section does not change the Fredholm property** of the linearization at a smooth point. -/
theorem isFredholm_scDeriv_sub {U : Set (E 0)} (hU : IsScDomain E U) {g s : E 0 → F 0} (hg : IsScSmooth U g) (hs : IsScPlus U s) {z : E 1} (hz : E.toBase 1 z ∈ U) (hzs : E.toBase 1 z ∈ E.smooth) (hF : (scDeriv U g z).IsFredholm) :
    (scDeriv U (fun v => g v - s v) z).IsFredholm := by
  have hzl : z ∈ E.lvlSet U 1 := hz
  have hss := hs.isScSmooth hU
  have d1 := (hg.isSc1.isSc1With_scDeriv).hasFDerivWithinAt z hzl
  have d2 := (hss.isSc1.isSc1With_scDeriv).hasFDerivWithinAt z hzl
  have d3 := ((hg.sub hU hss).isSc1.isSc1With_scDeriv).hasFDerivWithinAt z hzl
  have h1 := (hU.uniqueDiffWithinAt 1 z hzl).eq d3 (d1.sub d2)
  have h2 : scDeriv U (fun v => g v - s v) z = scDeriv U g z + -scDeriv U s z := by
    refine ContinuousLinearMap.ext fun v => congrFun ((E.denseRange_inclK 0 1).equalizer (scDeriv U (fun v => g v - s v) z).continuous (scDeriv U g z + -scDeriv U s z).continuous (funext fun x => ?_)) v
    exact (DFunLike.congr_fun h1 x).trans (sub_eq_add_neg _ _)
  have hzl' : z ∈ E.smoothLvl 1 := by
    obtain ⟨z', h1, h2⟩ := exists_smoothLvl_one_of_mem_smooth hzs
    rwa [← E.toBase_injective 1 h1]
  rw [h2]
  exact isFredholm_add_isCompactOperator hF (hs.isCompactOperator_deriv hU hzl hzl').1.neg

/-- **The section `s(v) = Γ(r(c + v)) η`** in the coordinates centred at `c`. -/
def RetractBundle.shiftSec {C O : Set (E 0)} (D : RetractBundle E F C O) (r : ScRetraction E C) (c : E 0) (η : F 0) (v : E 0) : F 0 := D.gam (r (c + v)) η

/-- It is an sc⁺-section for a smooth value `η`. -/
theorem RetractBundle.isScPlus_shiftSec {C O : Set (E 0)} (D : RetractBundle E F C O) (r : ScRetraction E C) {c : E 0} (hc : c ∈ E.smooth) (hC : ∀ v, c + v ∈ C ↔ v ∈ C) (hrO : r.retract ⊆ O) {η : F 0} (hη : η ∈ F.smooth) :
    IsScPlus (RetractBundle.trRetr r hc hC).U (D.shiftSec r c η) := by
  have hU := (RetractBundle.trRetr r hc hC).relOpen
  have h1 : IsScSmooth (E := E) (F := E) (RetractBundle.trRetr r hc hC).U fun v => c + v := (isScSmooth_const_of_mem_smooth hU.isScDomain hc).add hU.isScDomain (isScSmooth_id hU.isScDomain)
  have h2 := ScFibMap.comp hU D.relOpen (IsScSmooth.comp hU.isScDomain r.isScDomain r.isScSmooth h1 fun v hv => hv) (fun v hv => D.mem_U (hrO (r.apply_mem_retract hv))) D.scFibMap_gam (ScFibMap.const hU (ScOperator.id F))
  exact h2.isScPlus_apply hU hη

end SFT

namespace SFT.Filler

open SFT BuildingDisks NodedSurface EndSystem EndBundle ChartData SecCoord RetractBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} {C : SecCoord X 𝒜 h}
  {Fc : FibreChange C} {D : X.CRData} {f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} {W : Set ((KSrc X 𝒜 h) 0)} {s₂ : ℝ}

/-! ## 2. The linearization at a point near the centre -/

lemma side_add (i : (NodedSurface.sigma X.Y).nodes) (b : Bool) (η η' : ((mapBundle 𝒜 h).sp 2 le_rfl) 0) (z : ℝ × ℝ) : side C i b (η + η') z = side C i b η z + side C i b η' z := by
  rw [side, map_add, _root_.add_apply, map_add, smul_add]; rfl

lemma HatAll.add {p : (KSrc X 𝒜 h) 0} {η η' : ((mapBundle 𝒜 h).sp 2 le_rfl) 0} (hη : HatAll C p η) (hη' : HatAll C p η') : HatAll C p (η + η') := fun i hi => by
  obtain ⟨h1, h2⟩ := hη i hi
  obtain ⟨k1, k2⟩ := hη' i hi
  refine ⟨fun s t' hs => ?_, fun s t' hs hs' => ?_⟩
  · rw [side_add, side_add, (h1 s t' hs).1, (h1 s t' hs).2, (k1 s t' hs).1, (k1 s t' hs).2, add_zero]; exact ⟨rfl, rfl⟩
  · simp only [side_add]
    refine ⟨(congrArg₂ (· + ·) (h2 s t' hs hs').1 (k2 s t' hs hs').1).trans ?_, (congrArg₂ (· + ·) (h2 s t' hs hs').2 (k2 s t' hs hs').2).trans ?_⟩ <;> module

set_option maxHeartbeats 1600000 in
/-- **The kernel of `Dr(p)` and the filler at the points near a building.** The statement of `IsFilledSection.exists_near` for all smooth points `p` of the model near the centre with `f(p)` in the fibre: `K` is the linearization of `kfix` at `p`, and `L v` is the derivative of `f(p + t v) - f(p)` for the smooth
directions `v` with `kfix (p + t v) = p`. Then

* `K v = 0` and `L v` in the fibre at `p` imply `v = 0`;
* for every smooth form `η` there is `v` with `K v = 0` such that `η - L v` is in the fibre at `p`. -/
theorem IsFilledSection.exists_near_shift (hf : IsFilledSection Fc D f W s₂) (hL : LinkNear C) : ∃ W' ⊆ W, IsOpen W' ∧ kcen X 𝒜 h ∈ W' ∧ ∀ p ∈ W' ∩ C.kcore, p ∈ (KSrc X 𝒜 h).smooth → HatAll C p (f p) →
    ∀ (K : (KSrc X 𝒜 h) 0 →L[ℝ] (KSrc X 𝒜 h) 0) (L : (KSrc X 𝒜 h) 0 →L[ℝ] ((mapBundle 𝒜 h).sp 2 le_rfl) 0), (∀ v, parOp X 𝒜 h 0 (K v) = parOp X 𝒜 h 0 v) → (∀ v, K v = 0 → v ∈ closure {w | w ∈ (KSrc X 𝒜 h).smooth ∧ K w = 0}) →
      (∀ v ∈ (KSrc X 𝒜 h).smooth, v.1.1 = 0 → Tendsto (fun t : ℝ => t⁻¹ • (kfix C (p + t • v) - p)) (𝓝[>] 0) (𝓝 (K v))) → (∀ v ∈ (KSrc X 𝒜 h).smooth, v.1.1 = 0 → (∀ᶠ t : ℝ in 𝓝[>] 0, kfix C (p + t • v) = p) → Tendsto (fun t : ℝ => t⁻¹ • (f (p + t • v) - f p)) (𝓝[>] 0) (𝓝 (L v))) →
        (∀ v, K v = 0 → HatAll C p (L v) → v = 0) ∧ ∀ η ∈ ((mapBundle 𝒜 h).sp 2 le_rfl).smooth, ∃ v, K v = 0 ∧ HatAll C p (η - L v) := by
  classical
  obtain ⟨𝒵, 𝒩, hrd⟩ := hf.exists_charts
  obtain ⟨W₁, a1, s₃, hcr⟩ := exists_readsCRH 𝒵 𝒩 hL Fc D
  obtain ⟨W₂, b1, b2, b3, hkc⟩ := hf.exists_mem_kcore
  have hs0 := Fc.one_le
  have hs1 := C.T.one_le
  set S := max (max s₂ s₃) (max (Fc.s₀ + 3) C.T.s₁) with hSd
  have S1 : s₂ ≤ S := (le_max_left _ _).trans (le_max_left _ _)
  have S2 : s₃ ≤ S := (le_max_right _ _).trans (le_max_left _ _)
  have S3 : Fc.s₀ + 3 ≤ S := (le_max_left _ _).trans (le_max_right _ _)
  have S4 : C.T.s₁ ≤ S := (le_max_right _ _).trans (le_max_right _ _)
  have S0 : 0 < S := by linarith
  obtain ⟨W₃, c1, c2, c3⟩ := exists_gaugeDom C S
  obtain ⟨W₄, d1, d2, d3⟩ := _root_.mem_nhds_iff.1 (eventually_all.2 fun e => eventually_nodeJ_sq (𝒜 := 𝒜) (h := h) (C := C) e (𝒩 e).near)
  obtain ⟨W₅, e1, e2, e3⟩ := _root_.mem_nhds_iff.1 a1
  obtain ⟨R, Wr, r1, r2, r3, -, r5, -, -, -, -⟩ := exists_retraction_fix (C := C) (Filter.univ_mem)
  refine ⟨W₂ ∩ W₃ ∩ W₄ ∩ W₅ ∩ Wr, fun p hp => b1 hp.1.1.1.1, (((b2.inter c1).inter d2).inter e2).inter r1, ⟨⟨⟨⟨b3, c2⟩, d3⟩, e3⟩, r3⟩, fun p hp hps hp0 K L hK hcl hKd hLd => ?_⟩
  set W' := W₂ ∩ W₃ ∩ W₄ ∩ W₅ ∩ Wr with hW'
  have oW' : IsOpen W' := (((b2.inter c1).inter d2).inter e2).inter r1
  have hpq : p ∈ kquad X 𝒜 h := hp.2.1
  have hpd : GaugeDom C S p := c3 p ⟨hp.1.1.1.1.2, hpq⟩
  -- the operators at the pairs
  have hO : ∀ j, Nonempty (PairOps 𝒵 𝒩 p j) := exists_pairOps 𝒵 𝒩 hpd.1 (fun j hj => by linarith [hpd.2 j hj]) fun e a x => d1 hp.1.1.1.2 e a x
  let O : ∀ j, PairOps 𝒵 𝒩 p j := fun j => (hO j).some
  have hR1 : ∀ j, ∀ q ∈ W' ∩ kquad X 𝒜 h, ReadsPair C j S (f q) (crElH 𝒵 𝒩 j q + fillEl 𝒵 𝒩 j q) := fun j q hq => (hrd j q ⟨b1 hq.1.1.1.1.1, hq.2⟩).mono S1
  have hR2 : ReadsCRH 𝒵 𝒩 Fc D W' S := fun j q hq => (hcr j q ⟨e1 hq.1.1.2, hq.2⟩).mono S2
  -- points `p + v` with equal parameters
  have hquad : ∀ {v : (KSrc X 𝒜 h) 0}, v.1.1 = 0 → p + v ∈ kquad X 𝒜 h := fun {v} hv m => by
    change 0 ≤ p.1.1 m + v.1.1 m
    rw [hv]; exact (add_zero (p.1.1 m)).symm ▸ hpq m
  have hKr : ∀ {v}, K v = 0 → v.1.1 = 0 ∧ v.1.2.1 = 0 ∧ v.2 = 0 := fun {v} hv => by
    have h1 := hK v
    rw [hv, map_zero, parOp_apply] at h1
    exact ⟨(congrArg (fun q : (KSrc X 𝒜 h) 0 => q.1.1) h1).symm, (congrArg (fun q : (KSrc X 𝒜 h) 0 => q.1.2.1) h1).symm, (congrArg (fun q : (KSrc X 𝒜 h) 0 => q.2) h1).symm⟩
  have hreads : ∀ {v}, SameP C (p + v) p → kfix C (p + v) = p → p + v ∈ W' → ∀ j, ReadsPair C j S (f (p + v) - f p) ((O j).F (unE C j (readK C j (p + v)))) := fun {v} hs hk hv j => by
    have hv0 : v.1.1 = 0 := add_eq_left.1 (show p.1.1 + v.1.1 = p.1.1 from hs.r)
    have h1 := reads_filler S0 hR1 hR2 ⟨hp.1, hpq⟩ hp.2 hpd.1 ⟨hv, hquad hv0⟩ hk j
    rw [(O j).fill_eq _ hs.r hs.a (hs.sameE j)] at h1
    exact h1
  have hoff : ∀ {v}, v.1.1 = 0 → kfix C (p + v) = p → p + v ∈ W' → ∀ y ∉ (endSystem δ X.hB).pts, (∀ i b, ∀ z : ℝ × ℝ, y = neckPt X i b z → hatPar (C.fwd (inclK p)).1 i ≠ 0 → z.1 ≤ glLength (hatPar (C.fwd (inclK p)).1 i) / 2 - 1) →
      evM 𝒜 h y (f (p + v) - f p) = 0 := fun {v} hv0 hk hv y hy hc => by
    have h1 := hf.eq_core (p + v) ⟨b1 hv.1.1.1.1, hquad hv0⟩ y hy fun i b z e hi => by rw [aK_eq_of_kfix hk] at hi ⊢; exact hc i b z e hi
    have h2 := hf.eq_core p ⟨b1 hp.1.1.1.1.1, hpq⟩ y hy hc
    rw [kfix_eq_self C hp.2] at h2
    rw [map_sub, h1, hk, ← h2, sub_self]
  -- small multiples
  have hsmall : ∀ v : (KSrc X 𝒜 h) 0, ∀ᶠ t : ℝ in 𝓝[>] 0, p + t • v ∈ W' := fun v => by
    have h1 : Continuous fun t : ℝ => p + t • v := continuous_const.add (continuous_id.smul continuous_const)
    have h2 := h1.tendsto 0
    rw [zero_smul, add_zero] at h2
    exact (h2.mono_left nhdsWithin_le_nhds).eventually (oW'.mem_nhds hp.1)
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
  -- smooth directions in the kernel
  have hM0 : ∀ v ∈ (KSrc X 𝒜 h).smooth, K v = 0 → SameP C (p + v) p ∧ kfix C (p + v) = p ∧ (p + v ∈ W' → f (p + v) - f p = L v) := fun v hvs hv => by
    obtain ⟨n1, n2, n3⟩ := hKr hv
    have h1 := hKd v hvs n1
    rw [hv] at h1
    have hs := sameP_of_deriv n1 n2 n3 h1
    have hk : kfix C (p + v) = p := by
      refine sub_eq_zero.1 (tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h1)
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [kfix_line O hp.2 hs t, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (ne_of_gt ht), one_smul]
    have hkt' : ∀ t : ℝ, kfix C (p + t • v) = p := fun t => by rw [kfix_line O hp.2 hs t, hk, sub_self, smul_zero, add_zero]
    refine ⟨hs, hk, fun hvW => tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) (hLd v hvs n1 (Eventually.of_forall hkt'))⟩
    filter_upwards [self_mem_nhdsWithin, hsmall v] with t ht htW
    have hkt := hkt' t
    have n1' : (t • v).1.1 = 0 := (congrArg (t • ·) n1).trans (smul_zero t)
    have h3 : (-t) • (f (p + v) - f p) + (f (p + t • v) - f p) = 0 := by
      refine eq_zero_of_reads Fc (by linarith) hpd (fun y hy hc => ?_) fun j b z hz => ?_
      · rw [map_add, map_smul, hoff n1 hk hvW y hy hc, hoff n1' hkt htW y hy hc, smul_zero, add_zero]
      · have h4 := (hreads hs hk hvW j).lin S0 (hreads (hs.line t) hkt htW j) (-t)
        have h5 : (-t) • (O j).F (unE C j (readK C j (p + v))) + t • (O j).F (unE C j (readK C j (p + v))) = 0 := by rw [neg_smul, neg_add_cancel]
        rw [F_line O hp.2 hs, h5] at h4
        exact h4.zero S0 b hz
    rw [neg_smul, neg_add_eq_zero] at h3
    rw [← h3, smul_smul, inv_mul_cancel₀ (ne_of_gt ht), one_smul]
  -- all directions in the kernel
  have hM : ∀ v, K v = 0 → p + v ∈ W' → SameP C (p + v) p ∧ kfix C (p + v) = p ∧ f (p + v) - f p = L v := fun v hv hvW => by
    obtain ⟨n1, n2, n3⟩ := hKr hv
    obtain ⟨w, hw, hwt⟩ := mem_closure_iff_seq_limit.1 (hcl v hv)
    have ht : Tendsto (fun n => p + w n) atTop (𝓝 (p + v)) := tendsto_const_nhds.add hwt
    have htW : ∀ᶠ n in atTop, p + w n ∈ W' := ht.eventually (oW'.mem_nhds hvW)
    have hc : Continuous (secO (X := X) (𝒜 := 𝒜) (h := h)) := (kerIncl X 𝒜 h 0).continuous.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))
    have hs : SameP C (p + v) p := by
      refine ⟨?_, ?_, ?_, ?_, fun e => ?_⟩
      · change p.1.1 + v.1.1 = _; rw [n1, add_zero]
      · change p.1.2.1 + v.1.2.1 = _; rw [n2, add_zero]
      · change p.2 + v.2 = _; rw [n3, add_zero]
      · exact tendsto_nhds_unique (((continuous_fst.comp hc).tendsto (p + v)).comp ht) (tendsto_const_nhds.congr fun n => ((hM0 _ (hw n).1 (hw n).2).1.par).symm)
      · exact tendsto_nhds_unique ((((continuous_ndVal e).comp hc).tendsto (p + v)).comp ht) (tendsto_const_nhds.congr fun n => ((hM0 _ (hw n).1 (hw n).2).1.node e).symm)
    have htQ : Tendsto (fun n => p + w n) atTop (𝓝[W' ∩ kquad X 𝒜 h] (p + v)) := tendsto_nhdsWithin_iff.2 ⟨ht, htW.mono fun n hn => ⟨hn, hquad (hKr (hw n).2).1⟩⟩
    have hvQ : p + v ∈ W' ∩ kquad X 𝒜 h := ⟨hvW, hquad n1⟩
    have k1 : ContinuousOn (kfix C) (W' ∩ kquad X 𝒜 h) := by
      have h1 : ContinuousOn R R.U := (R.isScSmooth 0).continuousOn_base
      exact (h1.congr fun q _ => (r5 q).symm).mono fun q hq => by rw [r2]; exact ⟨hq.1.2, hq.2⟩
    have k2 : ContinuousOn f (W' ∩ kquad X 𝒜 h) := (hf.smooth 0).continuousOn_base.mono fun q hq => ⟨b1 hq.1.1.1.1.1, hq.2⟩
    refine ⟨hs, ?_, ?_⟩
    · exact tendsto_nhds_unique ((k1 _ hvQ).tendsto.comp htQ) (tendsto_const_nhds.congr fun n => (hM0 _ (hw n).1 (hw n).2).2.1.symm)
    · exact tendsto_nhds_unique (((k2 _ hvQ).tendsto.comp htQ).sub_const (f p)) (((L.continuous.tendsto v).comp hwt).congr' (htW.mono fun n hn => ((hM0 _ (hw n).1 (hw n).2).2.2 hn).symm))
  refine ⟨fun v hv hH => ?_, fun η hη => ?_⟩
  · -- injectivity
    obtain ⟨t, ht, htW⟩ := (hpos.and (hsmall v)).exists
    obtain ⟨q1, q2, q3⟩ := hM (t • v) (by rw [map_smul, hv, smul_zero]) htW
    have h1 : p + t • v ∈ C.kcore := by
      refine hkc _ ⟨htW.1.1.1.1, hquad ((congrArg (t • ·) (hKr hv).1).trans (smul_zero t))⟩ ?_
      have h3 : HatAll C p (f (p + t • v)) := by
        rw [← sub_add_cancel (f (p + t • v)) (f p), q3, map_smul]
        exact (hH.smul t).add hp0
      intro i hi
      rw [aK_eq_of_kfix q2] at hi ⊢
      exact h3 i hi
    rw [kfix_eq_self C h1] at q2
    exact (smul_eq_zero.1 (add_eq_left.1 q2)).resolve_left (ne_of_gt ht)
  · -- the range is dense
    obtain ⟨G⟩ := nonempty_gaugeOps Fc
    let g : ∀ j, ScOperator (pairY X j) (pairY X j) := fun j => SFT.gluCut 2 (wtP X j) (wtP_pos X j).le (wtP_mono X j) X.hβ (Option (Fin (finrank ℝ E))) (aK C j p)
    have hgg : ∀ j x, g j 0 (g j 0 x) = g j 0 x := fun j x => SFT.gluCut_idem X.hβ ((norm_glE (hpd.1.2 j)).trans_le (SFT.quarter_le_stepRad (by norm_num))) 0 x
    have hy : ∀ j, G.R j 0 η - g j 0 (G.R j 0 η) ∈ (pairY X j).smooth := fun j => Submodule.sub_mem _ (op_mem_smooth _ hη) (op_mem_smooth _ (op_mem_smooth _ hη))
    choose k hk hkπ hkF using fun j => (O j).surj _ (hy j) (by change g j 0 _ = 0; rw [map_sub, hgg, sub_self])
    obtain ⟨v, hvs, hs, hkv, hF⟩ := exists_line O hp.2 hps k hk hkπ
    have hv0 : v.1.1 = 0 := add_eq_left.1 (show p.1.1 + v.1.1 = p.1.1 from hs.r)
    have hKv : K v = 0 := by
      refine tendsto_nhds_unique (hKd v hvs hv0) (tendsto_const_nhds.congr fun t => ?_)
      rw [kfix_line O hp.2 hs t, hkv, sub_self, smul_zero, add_zero, sub_self, smul_zero]
    refine ⟨v, hKv, ?_⟩
    obtain ⟨t, ht, htW⟩ := (hpos.and (hsmall v)).exists
    have ht0 : t ≠ 0 := ne_of_gt ht
    obtain ⟨q1, q2, q3⟩ := hM (t • v) (by rw [map_smul, hKv, smul_zero]) htW
    -- the reading of `η`
    have hη' : ∀ j, ReadsPair C j S η (G.R j 0 η) := fun j hk' g' hg' b s t' hs' => by
      have h1 := G.R_rep j hk' η g' hg' b (s, t') (show 0 < s by linarith)
      rw [h1, cutAt_one (by change Fc.s₀ + 2 + 1 ≤ s; linarith), one_smul]
    refine hatAll_of_reads hpd (x := fun j => g j 0 (G.R j 0 η)) (fun j => ?_) fun j => hgg j _
    have h1 := (hreads q1 q2 htW j).lin S0 (hη' j) (-t⁻¹)
    rw [q3, map_smul, F_line O hp.2 hs, hF, hkF, smul_smul, smul_smul, neg_mul, inv_mul_cancel₀ ht0, neg_one_smul, neg_one_smul, neg_add_eq_sub, neg_add_eq_sub, sub_sub_cancel] at h1
    exact h1

/-! ## 3. The data of the filler -/

set_option maxHeartbeats 1600000 in
/-- **The data of the filler at the smooth points near a building** (HWZ, Definition 3.1.7 (3), after the subtraction of a local sc⁺-section). There is a neighbourhood `W'` of the centre `c` with the following property. Let `r` be the retraction with fixed parameters, defined in `W'`, and `𝓜` a strong bundle over the
model whose fibre at `p` consists of the forms with `HatEq` on all necks with `a ≠ 0`, with the Cauchy–Riemann section as a section. Let `z` be a smooth point of the retract at which the linearization of `v ↦ f(c + v)` is a Fredholm operator, and `s(v) = Γ(r(c + v)) f(c + z)`. Then `s` is an sc⁺-section, and the
linearization of `v ↦ f(c + v) - s(v)` at `z` has the data `FillData` with the projections `Dr(z)` and `Γ(z)`. The condition `f(c + z) = 0` is not needed. -/
theorem IsFilledSection.exists_fillData_near_shift (hf : IsFilledSection Fc D f W s₂) (hL : LinkNear C) : ∃ W' ⊆ W, IsOpen W' ∧ kcen X 𝒜 h ∈ W' ∧ ∀ (r : ScRetraction (KSrc X 𝒜 h) (kquad X 𝒜 h)), (∀ p, r p = kfix C p) → r.U ⊆ W' →
    r.retract = r.U ∩ C.kcore → ∀ {O : Set ((KSrc X 𝒜 h) 0)} (hrO : r.retract ⊆ O) (𝓜 : RetractBundle (KSrc X 𝒜 h) ((mapBundle 𝒜 h).sp 2 le_rfl) (kquad X 𝒜 h) O),
    (∀ (p : O) (η : ((mapBundle 𝒜 h).sp 2 le_rfl) 0), η ∈ 𝓜.fib p ↔
      ∀ i, hatPar (C.fwd (inclK p.1)).1 i ≠ 0 → HatEq X.β (hatPar (C.fwd (inclK p.1)).1 i) (side C i true η) (side C i false η)) →
    (∀ u ∈ O, 𝓜.R (u, Fc.A (C.fwd (inclK u)) (D.s (C.fwd (inclK u)))) = (u, Fc.A (C.fwd (inclK u)) (D.s (C.fwd (inclK u))))) →
    ∀ (z : (KSrc X 𝒜 h) 1) (hzU : (KSrc X 𝒜 h).toBase 1 z ∈ (𝓜.tr r kcen_mem_smooth kcen_add_mem hrO).U), (KSrc X 𝒜 h).toBase 1 z ∈ (KSrc X 𝒜 h).smooth → (KSrc X 𝒜 h).toBase 1 z ∈ (trRetr r kcen_mem_smooth kcen_add_mem).retract →
      (scDeriv (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) (trRetr r kcen_mem_smooth kcen_add_mem).U (fun v => f (kcen X 𝒜 h + v)) z).IsFredholm →
        IsScPlus (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) (trRetr r kcen_mem_smooth kcen_add_mem).U (𝓜.shiftSec r (kcen X 𝒜 h) (f (kcen X 𝒜 h + (KSrc X 𝒜 h).toBase 1 z))) ∧
        ∃ d : SFT.Orientation.FillData (scDeriv (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) (trRetr r kcen_mem_smooth kcen_add_mem).U (fun v => f (kcen X 𝒜 h + v) - 𝓜.shiftSec r (kcen X 𝒜 h) (f (kcen X 𝒜 h + (KSrc X 𝒜 h).toBase 1 z)) v) z),
          d.p = scDeriv (trRetr r kcen_mem_smooth kcen_add_mem).U (trRetr r kcen_mem_smooth kcen_add_mem) z ∧ d.q = StrongRetr.ρCLM (𝓜.tr r kcen_mem_smooth kcen_add_mem hrO).isRetraction hzU := by
  obtain ⟨W', w1, w2, w3, key⟩ := hf.exists_near_shift hL
  refine ⟨W', w1, w2, w3, fun r hr hrW hrt O hrO 𝓜 hfib hs z hzU hzs hzr hF => ?_⟩
  set c := kcen X 𝒜 h with hc
  have hcs : c ∈ (KSrc X 𝒜 h).smooth := kcen_mem_smooth
  set r' := trRetr r kcen_mem_smooth kcen_add_mem with hr'
  set p := c + (KSrc X 𝒜 h).toBase 1 z with hp
  have hpr : p ∈ r.retract := (mem_trRetr_retract r kcen_mem_smooth kcen_add_mem).1 hzr
  have hpU : p ∈ r.U := r.retract_subset hpr
  have hpk : p ∈ C.kcore := by rw [hrt] at hpr; exact hpr.2
  have hzl : z ∈ (KSrc X 𝒜 h).lvlSet r'.U 1 := hzU
  have hrel := r'.relOpen
  have hg₀ : IsScSmooth (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) r'.U fun v => f (c + v) := by
    have h1 : IsScSmooth (E := KSrc X 𝒜 h) (F := KSrc X 𝒜 h) r'.U fun v => c + v := (isScSmooth_const_of_mem_smooth hrel.isScDomain hcs).add hrel.isScDomain (isScSmooth_id hrel.isScDomain)
    have h2 : r.U ⊆ W ∩ kquad X 𝒜 h := fun q hq => by
      obtain ⟨G, -, e⟩ := r.relOpen.relOpen
      exact ⟨w1 (hrW hq), (e.subset hq).2⟩
    exact IsScSmooth.comp hrel.isScDomain r.isScDomain (hf.smooth.of_subset r.isScDomain h2) h1 fun v hv => hv
  -- the section through `f(p)`
  have hfs : f p ∈ ((mapBundle 𝒜 h).sp 2 le_rfl).smooth := hg₀.mem_smooth hzU hzs
  set s := 𝓜.shiftSec r c (f p) with hsd
  have hsp : IsScPlus (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) r'.U s := 𝓜.isScPlus_shiftSec r kcen_mem_smooth kcen_add_mem hrO hfs
  have hg : IsScSmooth (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) r'.U fun v => f (c + v) - s v := hg₀.sub r'.isScDomain (hsp.isScSmooth r'.isScDomain)
  have hF' := isFredholm_scDeriv_sub r'.isScDomain hg₀ hsp hzU hzs hF
  have hr0 : r p = p := r.apply_eq_self_of_mem_retract hpr
  have hfc : ∀ x ∈ r'.retract, f (c + x) = Fc.A (C.fwd (inclK (c + x))) (D.s (C.fwd (inclK (c + x)))) := fun x hx => by
    have h1 := (mem_trRetr_retract r kcen_mem_smooth kcen_add_mem).1 hx
    rw [hrt] at h1; exact hf.eq_sec _ ⟨w1 (hrW h1.1), h1.2⟩
  have hfib0 : ∀ x ∈ r'.retract, (x, f (c + x)) ∈ (𝓜.tr r kcen_mem_smooth kcen_add_mem hrO).K := fun x hx => by
    refine (𝓜.tr r kcen_mem_smooth kcen_add_mem hrO).mem_K_iff.2 ⟨hx, ?_⟩
    simp only [hfc x hx]
    exact 𝓜.tr_sec r kcen_mem_smooth kcen_add_mem hrO hs x hx
  have hs0 : ∀ v, r (c + v) = p → s v = f p := fun v hv => by
    have h1 := (hfib0 _ hzr).2
    change 𝓜.gam (r p) (f p) = f p at h1
    change 𝓜.gam (r (c + v)) (f p) = f p
    rw [hv]; rwa [hr0] at h1
  have hz0 : f p - s ((KSrc X 𝒜 h).toBase 1 z) = 0 := by rw [hs0 _ hr0, sub_self]
  set K := scDeriv r'.U r' z with hKd
  set L := scDeriv (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) r'.U (fun v => f (c + v) - s v) z with hLd
  have dK := (r'.isScSmooth.isSc1.isSc1With_scDeriv).hasFDerivWithinAt z hzl
  have dL := (hg.isSc1.isSc1With_scDeriv).hasFDerivWithinAt z hzl
  -- the parameters
  have hT : ∀ v, parOp X 𝒜 h 0 (K v) = parOp X 𝒜 h 0 v := by
    have hT' : ∀ u, parOp X 𝒜 h 0 (r' u) = parOp X 𝒜 h 0 u := fun u => by
      change parOp X 𝒜 h 0 (r (c + u) - c) = _
      have h1 : parOp X 𝒜 h 0 (r (c + u)) = parOp X 𝒜 h 0 (c + u) := by rw [hr, parOp_apply, parOp_apply]; rfl
      rw [map_sub, h1, map_add, add_sub_cancel_left]
    have h1 : HasFDerivWithinAt (fun x : (KSrc X 𝒜 h) 1 => parOp X 𝒜 h 0 ((KSrc X 𝒜 h).toBase 1 x)) ((parOp X 𝒜 h 0).comp (K.comp ((KSrc X 𝒜 h).toBase 1))) ((KSrc X 𝒜 h).lvlSet r'.U 1) z :=
      ((parOp X 𝒜 h 0).hasFDerivAt.comp_hasFDerivWithinAt z dK).congr (fun x _ => (hT' _).symm) (hT' _).symm
    have h2 : HasFDerivWithinAt (fun x : (KSrc X 𝒜 h) 1 => parOp X 𝒜 h 0 ((KSrc X 𝒜 h).toBase 1 x)) ((parOp X 𝒜 h 0).comp ((KSrc X 𝒜 h).toBase 1)) ((KSrc X 𝒜 h).lvlSet r'.U 1) z := ((parOp X 𝒜 h 0).comp ((KSrc X 𝒜 h).toBase 1)).hasFDerivWithinAt
    have h3 := (r'.isScDomain.uniqueDiffWithinAt 1 z hzl).eq h1 h2
    exact fun v => congrFun (((KSrc X 𝒜 h).denseRange_inclK 0 1).equalizer ((parOp X 𝒜 h 0).continuous.comp K.continuous) (parOp X 𝒜 h 0).continuous (funext fun x => DFunLike.congr_fun h3 x)) v
  -- the kernel is the closure of its smooth points
  have hKK : ∀ v, K (K v) = K v := Polyfold.scDeriv_r_idem_at (𝓜.tr r kcen_mem_smooth kcen_add_mem hrO).relOpen (𝓜.tr r kcen_mem_smooth kcen_add_mem hrO).isRetraction hzr
  have hcl : ∀ v, K v = 0 → v ∈ closure {w | w ∈ (KSrc X 𝒜 h).smooth ∧ K w = 0} := fun v hv => by
    have h1 : Continuous fun w => w - K w := continuous_id.sub K.continuous
    have h3 : MapsTo (fun w => w - K w) ((KSrc X 𝒜 h).smooth : Set ((KSrc X 𝒜 h) 0)) {w | w ∈ (KSrc X 𝒜 h).smooth ∧ K w = 0} := fun w hw =>
      ⟨Submodule.sub_mem _ hw (r'.isScSmooth.isSc1.scDeriv_mem_smooth hzU hzs hw), by rw [map_sub, hKK, sub_self]⟩
    have h2 := map_mem_closure h1 ((KSrc X 𝒜 h).dense_smooth 0 v) h3
    simp only [hv, sub_zero] at h2
    exact h2
  -- lines in the domain
  have hline : ∀ v : (KSrc X 𝒜 h) 0, v.1.1 = 0 → ∀ᶠ t : ℝ in 𝓝[>] 0, (KSrc X 𝒜 h).toBase 1 z + t • v ∈ r'.U := fun v hv => by
    obtain ⟨G, hG, e⟩ := hrel.relOpen
    have h1 : Continuous fun t : ℝ => (KSrc X 𝒜 h).toBase 1 z + t • v := continuous_const.add (continuous_id.smul continuous_const)
    have h2 := h1.tendsto 0
    rw [zero_smul, add_zero] at h2
    have hz' : (KSrc X 𝒜 h).toBase 1 z ∈ G ∩ kquad X 𝒜 h := e ▸ hzU
    filter_upwards [(h2.mono_left nhdsWithin_le_nhds).eventually (hG.mem_nhds hz'.1)] with t ht
    rw [e]
    refine ⟨ht, fun m => ?_⟩
    change 0 ≤ ((KSrc X 𝒜 h).toBase 1 z).1.1 m + t * v.1.1 m
    rw [hv]
    change 0 ≤ ((KSrc X 𝒜 h).toBase 1 z).1.1 m + t * 0
    rw [mul_zero, add_zero]; exact hz'.2 m
  have hKt : ∀ v ∈ (KSrc X 𝒜 h).smooth, v.1.1 = 0 → Tendsto (fun t : ℝ => t⁻¹ • (kfix C (p + t • v) - p)) (𝓝[>] 0) (𝓝 (K v)) := fun v hvs hv => by
    obtain ⟨y, rfl⟩ := (KSrc X 𝒜 h).mem_smooth_iff.1 hvs 1
    refine (tendsto_dir (G := r') dK (hline _ hv)).congr fun t => ?_
    change t⁻¹ • (r (c + (_ + _)) - c - (r p - c)) = _
    rw [sub_sub_sub_cancel_right, hr0, ← add_assoc, hr]
  have hLt : ∀ v ∈ (KSrc X 𝒜 h).smooth, v.1.1 = 0 → (∀ᶠ t : ℝ in 𝓝[>] 0, kfix C (p + t • v) = p) → Tendsto (fun t : ℝ => t⁻¹ • (f (p + t • v) - f p)) (𝓝[>] 0) (𝓝 (L v)) := fun v hvs hv hk => by
    obtain ⟨y, rfl⟩ := (KSrc X 𝒜 h).mem_smooth_iff.1 hvs 1
    refine (tendsto_dir (G := fun v => f (c + v) - s v) dL (hline _ hv)).congr' ?_
    filter_upwards [hk] with t ht
    have h1 : c + ((KSrc X 𝒜 h).toBase 1 z + t • (KSrc X 𝒜 h).toBase 1 y) = p + t • (KSrc X 𝒜 h).toBase 1 y := (add_assoc _ _ _).symm
    change t⁻¹ • (f (c + (_ + _)) - s _ - (f p - s _)) = _
    rw [hz0, sub_zero, h1, hs0 _ (by rw [h1, hr]; exact ht)]
  have hps : p ∈ (KSrc X 𝒜 h).smooth := Submodule.add_mem _ hcs hzs
  -- the fibre
  have hfb : ∀ η, StrongRetr.ρ (𝓜.tr r kcen_mem_smooth kcen_add_mem hrO).R ((KSrc X 𝒜 h).toBase 1 z) η = η ↔ HatAll C p η := fun η =>
    ((𝓜.tr r kcen_mem_smooth kcen_add_mem hrO).mem_fib (u := ⟨_, hzr⟩)).symm.trans ((𝓜.mem_fib_tr r kcen_mem_smooth kcen_add_mem hrO).trans (hfib _ _))
  obtain ⟨k1, k2⟩ := key p ⟨hrW hpU, hpk⟩ hps ((hfb _).1 (hfib0 _ hzr).2) K L hT hcl hKt hLt
  refine ⟨hsp, ?_⟩
  refine SFT.Orientation.exists_fillData_at (𝓜.tr r kcen_mem_smooth kcen_add_mem hrO).relOpen (𝓜.tr r kcen_mem_smooth kcen_add_mem hrO).isRetraction (fb := fun v => f (c + v) - s v) hg hzr hzU (fun _ _ => rfl) (fun x hx => ?_) hz0 hF'
    (fun v hv hv' => k1 v hv ((hfb _).1 hv')) (((mapBundle 𝒜 h).sp 2 le_rfl).dense_smooth 0) fun η hη => ?_
  · have hx' : x ∈ r'.retract := hx
    rw [(𝓜.tr r kcen_mem_smooth kcen_add_mem hrO).image_eq]
    refine ⟨hx', ?_⟩
    have h1 := (hfib0 x hx').2
    have h2 : 𝓜.gam (r (c + x)) (s x) = s x := 𝓜.gam_gam (hrO (r.apply_mem_retract (r'.retract_subset hx'))) _
    change 𝓜.gam (r (c + x)) (f (c + x) - s x) = f (c + x) - s x
    change 𝓜.gam (r (c + x)) (f (c + x)) = f (c + x) at h1
    rw [map_sub, h1, h2]
  · obtain ⟨v, h1, h2⟩ := k2 η hη
    exact ⟨v, h1, (hfb _).2 h2⟩

end SFT.Filler
