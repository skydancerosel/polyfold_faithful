import GWMemoir.General.BubbleTreeState

/-!
# The limit map and the masses after a sphere is attached

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, Remark 4.10 (p. 104).  A sequence of glued surfaces `Y_n` is presented by gluing parameters of a
noded surface `S` (`GluedSeq`).  At a point `x` a sphere is attached with scales `r_n → 0`; the maps
`U_n` read on the sphere are the rescaled maps `ζ ↦ u_n(r_n ζ)`, which converge to a plane `w`.

* `tendsto_sum_structure`: `k_n ⊔ k' → k ⊔ k'` if `k_n → k`.
* `isJHolMap_of_local`, **`isJHolMap_attachLimit`**: the limit map `V ⊔ w` on `S ⊔ S²`.
* **`GluedSeq.attach`**, `GluedSeq.pull_attach_inl`, `GluedSeq.pull_attach_inr`: the new presentation.
* `SphereData`: the rescaled maps, the limit plane and the masses; `Rescaled.sphereData`,
  `SphereData.scale`.
* **`SphereData.mass_infty`**, `SphereData.mass_scl`, `SphereData.mass_aff`: the masses in the coordinates
  at `∞`, at `0` and at the points of concentration.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold Topology ContDiff ENNReal
open Set Filter MeasureTheory Metric Function

noncomputable section

namespace GWMemoir.General

/-! ## 1. Convergence of structures on a disjoint union -/

section Sum

variable {M M' : Type} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M]
  [TopologicalSpace M'] [ChartedSpace E2 M'] [IsManifold 𝓘(ℝ, E2) ∞ M']
  {k : AlmostComplexStructure E2 M} {k' : AlmostComplexStructure E2 M'}

lemma readE_eq_of_dc_eq {N N' : Type} [TopologicalSpace N] [ChartedSpace E2 N]
    [IsManifold 𝓘(ℝ, E2) ∞ N] [TopologicalSpace N'] [ChartedSpace E2 N'] [IsManifold 𝓘(ℝ, E2) ∞ N'] {φ : OpenPartialHomeomorph N ℂ}
    {φ' : OpenPartialHomeomorph N' ℂ} (hφ : SmoothChart φ) (hφ' : SmoothChart φ') {A : N → E2 →L[ℝ] E2}
    {A' : N' → E2 →L[ℝ] E2} {z : ℂ} (hz : z ∈ φ.target) (hz' : z ∈ φ'.target)
    (h : dc φ (φ.symm z) = dc φ' (φ'.symm z)) (hA : A (φ.symm z) = A' (φ'.symm z)) :
    readE φ A z = readE φ' A' z := by
  have h1 : dci φ (φ.symm z) = dci φ' (φ'.symm z) := by
    refine ContinuousLinearMap.ext fun w => ?_
    have h2 := hφ.dc_dci (φ.map_target hz) w
    have h3 := hφ'.dci_dc (φ'.map_target hz') (dci φ (φ.symm z) w)
    rw [← h, h2] at h3
    exact h3.symm
  rw [readE, readE, h, h1, hA]

lemma readE_chartInl {φ : OpenPartialHomeomorph M ℂ} (hφ : HolChart k φ) (h : HolChart (k.sum k')
    (chartInl φ : OpenPartialHomeomorph (M ⊕ M') ℂ)) (k₁ : AlmostComplexStructure E2 M) {z : ℂ}
    (hz : z ∈ φ.target) :
    readE (chartInl φ : OpenPartialHomeomorph (M ⊕ M') ℂ) (k₁.sum k').J z = readE φ k₁.J z := by
  refine readE_eq_of_dc_eq h.smoothChart hφ.smoothChart hz hz ?_ rfl
  have e := mfderiv_inl (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, ℂ))
    (chartInl φ : OpenPartialHomeomorph (M ⊕ M') ℂ) (φ.symm z)
  have e0 : ((chartInl φ : OpenPartialHomeomorph (M ⊕ M') ℂ) ∘ Sum.inl : M → ℂ) = φ :=
    funext fun q => chartInl_apply q
  rw [e0] at e
  exact e

lemma readE_chartInr {φ : OpenPartialHomeomorph M' ℂ} (hφ : HolChart k' φ) (h : HolChart (k.sum k')
    (chartInr φ : OpenPartialHomeomorph (M ⊕ M') ℂ)) (k₁ : AlmostComplexStructure E2 M) {z : ℂ}
    (hz : z ∈ φ.target) :
    readE (chartInr φ : OpenPartialHomeomorph (M ⊕ M') ℂ) (k₁.sum k').J z = readE φ k'.J z := by
  refine readE_eq_of_dc_eq h.smoothChart hφ.smoothChart hz hz ?_ rfl
  have e := mfderiv_inr (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, ℂ))
    (chartInr φ : OpenPartialHomeomorph (M ⊕ M') ℂ) (φ.symm z)
  have e0 : ((chartInr φ : OpenPartialHomeomorph (M ⊕ M') ℂ) ∘ Sum.inr : M' → ℂ) = φ :=
    funext fun q => chartInr_apply q
  rw [e0] at e
  exact e

/-- `k_n → k` implies `k_n ⊔ k' → k ⊔ k'`. -/
theorem tendsto_sum_structure {m m' : ℕ} {X : NodalSurface m} {X' : NodalSurface m'}
    {k : AlmostComplexStructure E2 X.S} {k' : AlmostComplexStructure E2 X'.S} {ι : Type*} {l : Filter ι}
    {kk : ι → AlmostComplexStructure E2 X.S} (h : Tendsto kk l (𝓝 k)) :
    Tendsto (fun n => (kk n).sum k') l (𝓝 (k.sum k')) := by
  refine tendsto_acs_of_pointJetConv ?_
  rintro (q | q)
  · obtain ⟨φ, hφ, hq⟩ := exists_holChart X k q
    have hφ' := holChart_chartInl (k' := k') hφ
    refine pointJetConv_readE_change hφ'.smoothChart (smoothChart_chartAt _) (x := Sum.inl q)
      ⟨q, hq, rfl⟩ (mem_chart_source _ _) ?_
    rw [chartInl_apply]
    refine (smoothConv_iff_pointJetConv.1 (smoothConv_readE h hφ.smoothChart (φ.map_source hq))).congr
      ?_ ?_
    · filter_upwards [eventually_snd (l := l) (φ.open_target.mem_nhds (φ.map_source hq))] with p hp
      exact readE_chartInl hφ hφ' (kk p.1) hp
    · filter_upwards [φ.open_target.mem_nhds (φ.map_source hq)] with z hz
      exact readE_chartInl hφ hφ' k hz
  · obtain ⟨φ, hφ, hq⟩ := exists_holChart X' k' q
    have hφ' := holChart_chartInr (k := k) hφ
    refine pointJetConv_readE_change hφ'.smoothChart (smoothChart_chartAt _) (x := Sum.inr q)
      ⟨q, hq, rfl⟩ (mem_chart_source _ _) ?_
    rw [chartInr_apply]
    refine (smoothConv_iff_pointJetConv.1 (smoothConv_readE (l := l) (kk := fun _ => k')
      tendsto_const_nhds hφ.smoothChart (φ.map_source hq))).congr ?_ ?_
    · filter_upwards [eventually_snd (l := l) (φ.open_target.mem_nhds (φ.map_source hq))] with p hp
      exact readE_chartInr hφ hφ' (kk p.1) hp
    · filter_upwards [φ.open_target.mem_nhds (φ.map_source hq)] with z hz
      exact readE_chartInr hφ hφ' k hz

end Sum

/-! ## 2. The limit map on the surface with an attached sphere -/

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {om : SymplecticForm E Q} {J : AlmostComplexStructure E Q} {m : ℕ}

/-- `J`-holomorphy can be tested in one holomorphic chart at every point. -/
theorem isJHolMap_of_local {X : NodalSurface m} {u : X.S → Q}
    (h : ∀ p, ∃ φ, P1soHolChart X φ ∧ p ∈ φ.source ∧ ∃ O, IsOpen O ∧ φ p ∈ O ∧ O ⊆ φ.target ∧
      IsJHol J (fun z => u (φ.symm z)) O) : IsJHolMap J X u := by
  intro ψ hψ
  refine isJHol_of_local fun z hz => ?_
  obtain ⟨φ, hφ, hp, O, hO, hpO, hOt, hu⟩ := h (ψ.symm z)
  have hc : ContinuousOn (fun w => φ (ψ.symm w)) (ψ.target ∩ ψ.symm ⁻¹' φ.source) :=
    φ.continuousOn.comp (ψ.continuousOn_symm.mono inter_subset_left) fun w hw => hw.2
  have hV := hc.isOpen_inter_preimage (ψ.symm.isOpen_inter_preimage φ.open_source) hO
  refine ⟨_, hV, ⟨⟨hz, hp⟩, hpO⟩, ?_⟩
  refine (hu.comp_hol hO hV (φ := fun w => φ (ψ.symm w)) (fun w hw =>
    (p1ua_trans_differentiableAt hψ hφ hw.1.1 hw.1.2).differentiableWithinAt)
    fun w hw => hw.2).congr hV fun w hw => ?_
  change u (ψ.symm w) = u (φ.symm (φ (ψ.symm w)))
  rw [φ.left_inv hw.1.2]

open Classical in
/-- The plane `w : ℂ → Q` as a map on the sphere, with the value `q` at `∞`. -/
def sphereMap (w : ℂ → Q) (q : Q) (p : S2) : Q := if p = inftyS then q else w (zetaS p)

lemma sphereMap_infty (w : ℂ → Q) (q : Q) : sphereMap w q inftyS = q := if_pos rfl

lemma sphereMap_zeta (w : ℂ → Q) (q : Q) (z : ℂ) : sphereMap w q (zetaS.symm z) = w z := by
  have h1 : zetaS.symm z ≠ inftyS := mem_zetaS_source.1 (zetaS.map_target (mem_univ _))
  rw [sphereMap, if_neg h1, zetaS_symm_apply]

lemma etaS_symm_zero : etaS.symm 0 = inftyS := by
  rw [← etaS_inftyS, etaS.left_inv inftyS_mem_etaS]

lemma etaS_symm_of_ne {z : ℂ} (hz : z ≠ 0) : etaS.symm z = zetaS.symm z⁻¹ := by
  have h1 : z ∈ etaS.target := by rw [etaS_target]; trivial
  have h2 : etaS (etaS.symm z) = z := etaS.right_inv h1
  have h3 : etaS.symm z ≠ inftyS := fun h => hz (by rw [← h2, h, etaS_inftyS])
  have h4 := stereo_mul (mem_zetaS_source.2 h3) (etaS.map_target h1)
  rw [h2] at h4
  rw [← zetaS.left_inv (mem_zetaS_source.2 h3), eq_inv_of_mul_eq_one_left h4]

/-- The map `V` on `S` and the plane `w` on the sphere. -/
def attachLimit {X : NodalSurface m} (V : X.S → Q) (w : ℂ → Q) (q : Q) : X.S ⊕ S2 → Q :=
  Sum.elim V (sphereMap w q)

theorem isJHolMap_attachLimit [CompactSpace Q] [T2Space Q] (hJ : IsCompatible om J) {X : NodalSurface m}
    (x : X.S) {V : X.S → Q} (hV : IsJHolMap J X V) {w : ℂ → Q} (hw : IsJHol J w univ)
    (hE : energy om J w univ ≠ ⊤) {q : Q} (hq : Tendsto w (cocompact ℂ) (𝓝 q)) :
    IsJHolMap J (attach X x) (attachLimit V w q) := by
  refine isJHolMap_of_local ?_
  rintro (p | p)
  · obtain ⟨φ, hφ, hp, -⟩ := p1so_exists_holChart X p
    have h1 := holChart_chartInl (k := X.j) (k' := jStd) ⟨hφ.smooth, hφ.smooth_symm, hφ.holo⟩
    exact ⟨chartInl φ, ⟨h1.smooth, h1.smooth_symm, h1.holo⟩, ⟨p, hp, rfl⟩, φ.target, φ.open_target,
      (congrArg (· ∈ φ.target) (chartInl_apply (M' := S2) p)).mpr (φ.map_source hp), subset_rfl, hV φ hφ⟩
  · by_cases hp : p = inftyS
    · obtain ⟨x', h1, h2⟩ := removable_singularity_at_infinity hJ hw hE
      cases tendsto_nhds_unique h1 hq
      have h3 := holChart_chartInr (k := X.j) (k' := jStd) holChart_etaS
      refine ⟨chartInr etaS, ⟨h3.smooth, h3.smooth_symm, h3.holo⟩, ⟨p, hp ▸ inftyS_mem_etaS, rfl⟩,
        univ, isOpen_univ, trivial, by rw [chartInr_target, etaS_target], ?_⟩
      refine h2.congr isOpen_univ fun z _ => ?_
      change sphereMap w q (etaS.symm z) = update (fun z => w z⁻¹) 0 q z
      by_cases hz : z = 0
      · rw [hz, etaS_symm_zero, sphereMap_infty, update_self]
      · rw [etaS_symm_of_ne hz, sphereMap_zeta, update_of_ne hz]
    · have h3 := holChart_chartInr (k := X.j) (k' := jStd) holChart_zetaS
      refine ⟨chartInr zetaS, ⟨h3.smooth, h3.smooth_symm, h3.holo⟩, ⟨p, mem_zetaS_source.2 hp, rfl⟩,
        univ, isOpen_univ, trivial, by rw [chartInr_target, zetaS_target], ?_⟩
      exact hw.congr isOpen_univ fun z _ => sphereMap_zeta w q z

/-! ## 3. The presentation with an attached sphere -/

section AttachSeq

variable {Y : ℕ → NodalSurface m} (D : GluedSeq Y) {x : D.X.S} {ψ : OpenPartialHomeomorph D.X.S ℂ}
  (l : SphereScale) (h : AttachDisk D.𝒟 x ψ)
  (hk : ∀ n, ∀ q ∈ ψ.symm '' closedBall 0 1, (D.k n).J q = D.X.j.J q) (r : ℕ → ℝ) (hr : ∀ n, 0 < r n)
  (hr2 : ∀ n, r n < 1 / 2) (hc : ∀ n, l.1 * ‖parAt x (D.c n)‖ < r n)
  (hr0 : Tendsto r atTop (𝓝 0)) (har : Tendsto (fun n => ‖parAt x (D.c n)‖ / r n) atTop (𝓝 0))

/-- **The presentation of `Y_n` with a sphere attached at `x`**, with the scales `r_n`. -/
def GluedSeq.attach : GluedSeq Y where
  X := General.attach D.X x
  𝒟 := attachDisks D.𝒟 l h
  c n := attachPar x l (D.c n) (r n) (hr n) (hr2 n) (hc n)
  k n := (D.k n).sum jStd
  agrees n := attach_agreesOn h (D.agrees n) (hk n)
  iso n := (attachIso h (hr n) (hr2 n) (hc n) (D.agrees n) (hk n)).trans (D.iso n)
  c_lim ξ := by
    have h1 : Tendsto (fun n => (2 * r n : ℂ)) atTop (𝓝 0) := by
      have := ((Complex.continuous_ofReal.tendsto 0).comp hr0).const_mul (2 : ℂ)
      simpa using this
    rcases nodal_cases x ξ with rfl | rfl | ⟨y, rfl⟩
    · simpa only [attachPar_base] using h1
    · simpa only [attachPar_infty] using h1
    · by_cases hy : y.1 = x ∨ (partner y).1 = x
      · have h2 : ∀ n, ‖(attachPar x l (D.c n) (r n) (hr n) (hr2 n) (hc n)).at' (nodeOld x y)‖ =
            l.1 * (‖parAt x (D.c n)‖ / r n) := fun n => by
          rw [attachPar_old_of x y hy, norm_scale_div (hr n), mul_div_assoc]
          congr 3
          rcases hy with hy | hy
          · rw [parAt_of_eq x _ hy]
          · rw [parAt_of_eq x _ hy, PlumbingPar.at_partner]
        refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
        simp only [h2]
        simpa using har.const_mul l.1
      · simpa only [attachPar_old_of_not x y hy] using D.c_lim y
  k_lim := tendsto_sum_structure (X' := sphere3) D.k_lim

variable {hr hr2 hc} (U : ∀ n, (Y n).S → Q)

/-- The maps on `S`. -/
lemma GluedSeq.pull_attach_inl {n : ℕ} {q : D.X.S} (hq : (Sum.inl q : D.X.S ⊕ S2) ∈
    (attachDisks D.𝒟 l h).dom (attachPar x l (D.c n) (r n) (hr n) (hr2 n) (hc n))) :
    (D.attach l h hk r hr hr2 hc hr0 har).pull U n (Sum.inl q) = D.pull U n q :=
  congrArg (fun p => U n ((D.iso n).φ p))
    (attachIso_proj h (hr n) (hr2 n) (hc n) (D.agrees n) (hk n) hq)

/-- The maps on the sphere are the rescaled maps. -/
lemma GluedSeq.pull_attach_inr {n : ℕ} {p : S2} (hp : (Sum.inr p : D.X.S ⊕ S2) ∈
    (attachDisks D.𝒟 l h).dom (attachPar x l (D.c n) (r n) (hr n) (hr2 n) (hc n))) :
    (D.attach l h hk r hr hr2 hc hr0 har).pull U n (Sum.inr p) =
      D.pull U n (ψ.symm (0 + (r n : ℂ) * zetaS p)) := by
  rw [zero_add]
  exact congrArg (fun p => U n ((D.iso n).φ p))
    (attachIso_proj h (hr n) (hr2 n) (hc n) (D.agrees n) (hk n) hp)

end AttachSeq

/-! ## 4. The rescaled maps -/

section Planar

/-- The rescaled maps at a point of concentration, independently of the size of the disc. -/
structure SphereData (om : SymplecticForm E Q) (J : AlmostComplexStructure E Q) (ε : ℝ)
    (u : ℕ → ℂ → Q) (a : ℕ → ℝ) (M : ℝ≥0∞) (r : ℕ → ℝ) (w : ℂ → Q) (q : Q)
    (F : Finset ℂ) (μ : ℂ → ℝ≥0∞) (M' : ℝ≥0∞) : Prop where
  pos : ∀ n, 0 < r n
  r0 : Tendsto r atTop (𝓝 0)
  ar0 : Tendsto (fun n => a n / r n) atTop (𝓝 0)
  norm_le : ∀ p ∈ F, p ≠ 0 ∧ ‖p‖ ≤ 1
  hol : IsJHol J w univ
  fin : energy om J w univ ≠ ⊤
  conv : SmoothLocConv E (fun n z => u n (0 + (r n : ℂ) * z)) w ({0}ᶜ \ F)
  mass : ∀ p ∈ F, ENNReal.ofReal ε ≤ μ p ∧
    LimMass (fun ρ n => energy om J (fun z => u n (0 + (r n : ℂ) * z)) (ball p ρ)) (μ p)
  mass_zero : LimMass (fun ρ n => energy om J (fun z => u n (0 + (r n : ℂ) * z))
    (annulus (a n / r n / ρ) ρ)) M'
  mass_zero' : M' = 0 ∨ ENNReal.ofReal ε ≤ M'
  neck : LimMass (fun ρ n => energy om J (u n) (annulus (r n / ρ) ρ)) 0
  infinity : Tendsto w (cocompact ℂ) (𝓝 q)
  sum_le : M' + ∑ p ∈ F, μ p + energy om J w univ ≤ M

/-- An upper bound for a family of energies with limit mass zero. -/
lemma LimMass.zero_of_le {e e' : ℝ → ℕ → ℝ≥0∞} (h : LimMass e 0) (he : ∀ k, Monotone fun ρ => e ρ k)
    {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (hle : ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → ∀ᶠ k in atTop, e' ρ k ≤ e ρ k) :
    LimMass e' 0 := by
  refine LimMass.zero_of fun c hc => ?_
  obtain ⟨ρ, hρ, h1⟩ := h.upper c hc
  refine ⟨min ρ ρ₀, lt_min hρ hρ₀, ?_⟩
  filter_upwards [h1, hle _ (lt_min hρ hρ₀) (min_le_right _ _)] with k h2 h3
  exact h3.trans_lt ((he k (min_le_left _ _)).trans_lt h2)

lemma Rescaled.sphereData {ε : ℝ} {u : ℕ → ℂ → Q} {a : ℕ → ℝ} {b : ℝ} {v : ℂ → Q} {M : ℝ≥0∞} {r : ℕ → ℝ}
    {w : ℂ → Q} {F : Finset ℂ} {μ : ℂ → ℝ≥0∞} {M' : ℝ≥0∞} (R : Rescaled om J ε u a b v M r w F μ M')
    (h : BubbleNeckData om J u a b v M) : SphereData om J ε u a M r w (v 0) F μ M' where
  pos := R.pos
  r0 := R.r0
  ar0 := R.ar0
  norm_le := R.norm_le
  hol := R.hol
  fin := ne_top_of_le_ne_top h.mass_ne_top (le_trans le_add_self R.sum_le)
  conv := R.conv
  mass p hp := by
    refine ⟨(R.mass p hp).1, (R.mass p hp).2.congr_small (ρ₀ := ‖p‖ / 2)
      (fun n ρ ρ' h => energy_mono _ (inter_subset_inter_left _ (ball_subset_ball h)))
      (fun n ρ ρ' h => energy_mono _ (ball_subset_ball h))
      (half_pos (norm_pos_iff.2 (R.norm_le p hp).1)) fun ρ hρ hρ1 => ?_⟩
    have h0 := norm_pos_iff.2 (R.norm_le p hp).1
    have h1 : ∀ᶠ n in atTop, a n / r n < ‖p‖ / 2 := R.ar0.eventually (gt_mem_nhds (half_pos h0))
    have h2 : ∀ᶠ n in atTop, r n < b / 2 := R.r0.eventually (gt_mem_nhds (half_pos h.hb))
    filter_upwards [h1, h2] with n h3 h4
    rw [inter_eq_left.2 fun z hz => ?_]
    have h5 : ‖z - p‖ < ρ := mem_ball_iff_norm.1 hz
    have h6 := norm_sub_norm_le p z
    have h7 := norm_sub_norm_le z p
    rw [norm_sub_rev] at h6
    have h8 : 2 < b / r n := by rw [lt_div_iff₀ (R.pos n)]; linarith
    have h9 := (R.norm_le p hp).2
    exact ⟨by linarith, by linarith⟩
  mass_zero := R.mass_zero
  mass_zero' := R.mass_zero'
  neck := R.neck
  infinity := R.infinity
  sum_le := R.sum_le

/-- A change of the scale of the coordinate, for discs. -/
lemma SphereData.scale {ε : ℝ} {u : ℕ → ℂ → Q} {M : ℝ≥0∞} {r : ℕ → ℝ}
    {w : ℂ → Q} {q : Q} {F : Finset ℂ} {μ : ℂ → ℝ≥0∞} {M' : ℝ≥0∞}
    (R : SphereData om J ε u (fun _ => 0) M r w q F μ M') {b : ℝ} (hb : 0 < b)
    (hu : ∀ n, IsJHol J (u n) (annulus 0 b)) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    SphereData om J ε (fun n z => u n (0 + (s : ℂ) * z)) (fun _ => 0) M (fun n => r n / s) w q F μ M' := by
  have hsc : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have h1 : ∀ n (z : ℂ), (0 : ℂ) + (s : ℂ) * (0 + ((r n / s : ℝ) : ℂ) * z) = 0 + (r n : ℂ) * z :=
    fun n z => by
      push_cast
      field_simp
      ring
  refine ⟨fun n => div_pos (R.pos n) hs, by simpa using R.r0.div_const s, by simp, R.norm_le, R.hol,
    R.fin, ?_, fun p hp => ?_, ?_, R.mass_zero', ?_, R.infinity, R.sum_le⟩
  · simp only [h1]; exact R.conv
  · simp only [h1]; exact R.mass p hp
  · simp only [h1, zero_div]; simpa only [zero_div] using R.mass_zero
  · refine R.neck.zero_of_le (ρ₀ := b) (fun n => monotone_neck _ (R.pos n).le) hb fun ρ hρ hρb =>
      Eventually.of_forall fun n => ?_
    have h2 : (0 : ℝ) ≤ s * (r n / s / ρ) :=
      mul_nonneg hs.le (div_nonneg (div_nonneg (R.pos n).le hs.le) hρ.le)
    have h3 : s * ρ ≤ ρ := mul_le_of_le_one_left hρ.le hs1
    rw [energy_scale_annulus (hu n) hs h2 (h3.trans hρb)]
    refine energy_mono _ (annulus_mono ?_ h3)
    rw [div_div, mul_div_assoc', mul_div_mul_left _ _ hs.ne']

section Masses

variable {ε : ℝ} {u : ℕ → ℂ → Q} {a : ℕ → ℝ} {M : ℝ≥0∞} {r : ℕ → ℝ} {w : ℂ → Q} {q : Q}
  {F : Finset ℂ} {μ : ℂ → ℝ≥0∞} {M' : ℝ≥0∞} (R : SphereData om J ε u a M r w q F μ M')
  (hu : ∀ n, IsJHol J (u n) (annulus (a n) 1)) (ha : ∀ n, 0 ≤ a n)

lemma preimage_real_mul_annulus {r : ℝ} (hr : 0 < r) (a b : ℝ) :
    (fun z : ℂ => 0 + (r : ℂ) * z) ⁻¹' annulus a b = annulus (a / r) (b / r) := by
  rw [← preimage_mul_annulus hr (a / r) (b / r), mul_div_cancel₀ _ hr.ne', mul_div_cancel₀ _ hr.ne']

include R hu in
/-- The rescaled maps are holomorphic. -/
lemma SphereData.rescaled_hol (n : ℕ) :
    IsJHol J (fun z => u n (0 + (r n : ℂ) * z)) (annulus (a n / r n) (1 / r n)) := by
  have h1 := (hu n).comp_affine (isOpen_annulus _ _) 0 (r n)
  rwa [preimage_real_mul_annulus (R.pos n)] at h1

include R hu ha in
/-- No energy is lost at `∞`. -/
lemma SphereData.mass_infty : LimMass (fun ρ n => energy om J (fun z => u n (0 + (r n : ℂ) * (z / 2)⁻¹))
    (annulus (2 * r n / ρ) ρ)) 0 := by
  refine R.neck.zero_of_le (ρ₀ := 1) (fun n => monotone_neck _ (R.pos n).le) one_pos fun ρ hρ hρ1 => ?_
  have h1 : ∀ᶠ n in atTop, a n / r n < 1 := R.ar0.eventually (gt_mem_nhds one_pos)
  filter_upwards [h1] with n h2
  have hr := R.pos n
  have h3 : a n < r n := by rwa [div_lt_one hr] at h2
  have hrc : (2 * r n : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (by exact_mod_cast hr.ne')
  have hN : ‖(2 * r n : ℂ)‖ = 2 * r n := norm_two_mul_real hr
  have hsub : ∀ z ∈ annulus (2 * r n / ρ) ρ, z ≠ 0 := fun z hz =>
    ne_zero_of_mem_annulus (div_nonneg (by linarith) hρ.le) hz
  have e : (fun z : ℂ => u n (0 + (r n : ℂ) * (z / 2)⁻¹)) = fun z => u n ((2 * r n : ℂ) * z⁻¹) := by
    funext z; congr 1; rw [inv_div]; ring
  have hm : ∀ z ∈ annulus (2 * r n / ρ) ρ, (2 * r n : ℂ) * z⁻¹ ∈ annulus (2 * r n / ρ) ρ := fun z hz => by
    have h4 := norm_pos_iff.2 (hsub z hz)
    have h5 : ‖(2 * r n : ℂ) * z⁻¹‖ = 2 * r n / ‖z‖ := by rw [norm_mul, hN, norm_inv, div_eq_mul_inv]
    refine ⟨?_, ?_⟩
    · rw [h5]; exact div_lt_div_of_pos_left (by linarith) h4 hz.2
    · rw [h5, div_lt_iff₀ h4, ← div_lt_iff₀' hρ]; exact hz.1
  have h6 : annulus (2 * r n / ρ) ρ ⊆ annulus (r n / ρ) ρ :=
    annulus_mono (div_le_div_of_nonneg_right (by linarith) hρ.le) le_rfl
  have h7 : annulus (r n / ρ) ρ ⊆ annulus (a n) 1 :=
    annulus_mono (h3.le.trans (le_div_self hr.le hρ hρ1)) hρ1
  rw [e, energy_comp_hol (hu n) (isOpen_annulus _ _) (isOpen_annulus _ _)
    (φ := fun z => (2 * r n : ℂ) * z⁻¹) (V := annulus (2 * r n / ρ) ρ)
    (fun z hz => ((differentiableAt_inv (hsub z hz)).const_mul _).differentiableWithinAt)
    (fun z hz => h7 (h6 (hm z hz))) (isOpen_annulus _ _).measurableSet subset_rfl
    (fun z _ z' _ hzz => inv_injective (mul_left_cancel₀ hrc hzz))]
  refine energy_mono _ ?_
  rintro _ ⟨z, hz, rfl⟩
  exact h6 (hm z hz)

include R hu ha in
/-- The mass at `0`, in the coordinate `l z`. -/
lemma SphereData.mass_scl (l : SphereScale) : LimMass (fun ρ n => energy om J
    (fun z => u n (0 + (r n : ℂ) * (z / l.1))) (annulus (l.1 * a n / r n / ρ) ρ)) M' := by
  have hl := l.pos
  have hl1 : l.1⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [l.2])
  have key : ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → ∀ᶠ n in atTop, energy om J
      (fun z => u n (0 + (r n : ℂ) * (z / l.1))) (annulus (l.1 * a n / r n / ρ) ρ) =
      energy om J (fun z => u n (0 + (r n : ℂ) * z)) (annulus (a n / r n / ρ) (l.1⁻¹ * ρ)) := by
    intro ρ hρ hρ1
    filter_upwards [R.r0.eventually (gt_mem_nhds one_pos)] with n hn
    have hr := R.pos n
    have e : (fun z : ℂ => u n (0 + (r n : ℂ) * (z / l.1))) =
        fun z => u n (0 + (r n : ℂ) * (0 + ((l.1⁻¹ : ℝ) : ℂ) * z)) := by
      funext z; push_cast; congr 3; rw [zero_add, div_eq_inv_mul]
    have h1 : l.1⁻¹ * (l.1 * a n / r n / ρ) = a n / r n / ρ := by field_simp
    have h2 : a n / r n ≤ l.1⁻¹ * (l.1 * a n / r n / ρ) := by
      rw [h1]; exact le_div_self (div_nonneg (ha n) hr.le) hρ hρ1
    have h3 : l.1⁻¹ * ρ ≤ 1 / r n := by
      rw [le_div_iff₀ hr]
      have : l.1⁻¹ * ρ ≤ 1 := mul_le_one₀ hl1 hρ.le hρ1
      nlinarith [mul_nonneg (inv_nonneg.2 hl.le) hρ.le]
    have h4 := energy_scale_annulus (om := om) (R.rescaled_hol hu n) (inv_pos.2 hl) h2 h3
    rw [e, h4, h1]
  refine R.mass_zero.congr (fun ρ hρ => ⟨min ρ 1 / l.1, div_pos (lt_min hρ one_pos) hl, ?_⟩)
    fun ρ hρ => ⟨min ρ 1, lt_min hρ one_pos, ?_⟩
  · filter_upwards [key _ (lt_min hρ one_pos) (min_le_right _ _)] with n hn
    have h0 : 0 ≤ l.1 * a n / r n := div_nonneg (mul_nonneg hl.le (ha n)) (R.pos n).le
    refine le_trans ?_ (monotone_neck _ h0 (min_le_left ρ 1))
    change _ ≤ energy om J _ (annulus (l.1 * a n / r n / min ρ 1) (min ρ 1))
    rw [hn]
    refine energy_mono _ (annulus_mono ?_ (by rw [div_eq_inv_mul]))
    have h1 : min ρ 1 / l.1 ≤ min ρ 1 := div_le_self (lt_min hρ one_pos).le (by linarith [l.2])
    exact div_le_div_of_nonneg_left (div_nonneg (ha n) (R.pos n).le)
      (div_pos (lt_min hρ one_pos) hl) h1
  · filter_upwards [key _ (lt_min hρ one_pos) (min_le_right _ _)] with n hn
    rw [hn]
    refine le_trans (energy_mono _ (annulus_mono le_rfl ?_))
      (monotone_neck _ (div_nonneg (ha n) (R.pos n).le) (min_le_left ρ 1))
    exact mul_le_of_le_one_left (lt_min hρ one_pos).le hl1

include R hu ha in
/-- The mass at a point `p ∈ F`, in the coordinate `(z - p) / δ`. -/
lemma SphereData.mass_aff {p : ℂ} (hp : p ∈ F) {δ : ℝ} (hδ : 0 < δ) (hδp : δ < ‖p‖) (hδ1 : δ ≤ 1) :
    LimMass (fun ρ n => energy om J (fun z => u n (0 + (r n : ℂ) * (p + (δ : ℂ) * z)))
      (annulus (0 / ρ) ρ)) (μ p) := by
  have hδc : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
  have hball : ∀ ρ : ℝ, (fun z : ℂ => p + (δ : ℂ) * z) '' ball 0 ρ = ball p (δ * ρ) := fun ρ => by
    ext z
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hδ]
      exact mul_lt_mul_of_pos_left (by simpa using hz) hδ
    · intro hz
      refine ⟨(z - p) / δ, ?_, by
        change p + (δ : ℂ) * ((z - p) / δ) = z
        rw [mul_div_cancel₀ _ hδc]; ring⟩
      rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ,
        div_lt_iff₀' hδ]
      exact mem_ball_iff_norm.1 hz
  have h0 := norm_pos_iff.2 (R.norm_le p hp).1
  have key : ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → ∀ᶠ n in atTop, energy om J
      (fun z => u n (0 + (r n : ℂ) * (p + (δ : ℂ) * z))) (annulus (0 / ρ) ρ) =
      energy om J (fun z => u n (0 + (r n : ℂ) * z)) (ball p (δ * ρ)) := by
    intro ρ hρ hρ1
    filter_upwards [R.r0.eventually (gt_mem_nhds (half_pos one_pos)),
      R.ar0.eventually (gt_mem_nhds (sub_pos.2 hδp))] with n h1 h2
    rw [zero_div, energy_punctured, ← hball]
    refine energy_comp_affine (R.rescaled_hol hu n) (isOpen_annulus _ _) p hδc measurableSet_ball
      fun z hz => ?_
    have h3 : ‖(δ : ℂ) * z‖ ≤ δ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
      exact mul_le_of_le_one_right hδ.le ((mem_ball_zero_iff.1 hz).le.trans hρ1)
    have h4 := norm_add_le p ((δ : ℂ) * z)
    have h5 := norm_sub_le (p + (δ : ℂ) * z) ((δ : ℂ) * z)
    rw [add_sub_cancel_right] at h5
    have h6 : 2 < 1 / r n := by rw [lt_div_iff₀ (R.pos n)]; linarith
    have h7 := (R.norm_le p hp).2
    exact ⟨by linarith, by linarith⟩
  refine (R.mass p hp).2.congr (fun ρ hρ => ⟨δ * min ρ 1, mul_pos hδ (lt_min hρ one_pos), ?_⟩)
    fun ρ hρ => ⟨min ρ 1, lt_min hρ one_pos, ?_⟩
  · filter_upwards [key _ (lt_min hρ one_pos) (min_le_right _ _)] with n hn
    rw [← hn]; exact monotone_neck _ le_rfl (min_le_left ρ 1)
  · filter_upwards [key _ (lt_min hρ one_pos) (min_le_right _ _)] with n hn
    rw [hn]
    exact energy_mono _ (ball_subset_ball ((mul_le_of_le_one_left (lt_min hρ one_pos).le hδ1).trans
      (min_le_left _ _)))

end Masses

end Planar

end GWMemoir.General
