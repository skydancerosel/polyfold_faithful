import GWMemoir.Torus4GlobR4d

/-!
# Theorem 2.55 on the blocks for a smooth family of diffeomorphisms with parameters in a
# finite-dimensional space

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6 (Theorem 2.55, p. 56)
and §3.1 (p. 66); used for Lemmas 3.14–3.17 (the transitions between ghost-bubble charts of
`Z̄_{0,3}(ℙ¹, [ℙ¹])`).

`GWMemoir.t4r4_exists_blockFam` takes the parameter `κ` in `ℂ`.  The transitions between two
ghost-bubble charts move the main sphere by Möbius maps which depend on the gluing parameter and
on the moved point, `κ ∈ ℂ × ℝ²`.  The proof only uses that the parameter space is a
finite-dimensional normed space (compact closed balls, smooth bump functions, smooth Urysohn
functions on `κ`-space × `ℝ²`, and the family form `GWMemoir.Reparam255.rp255_isScFam` of
Theorem 2.55, stated for any parameter space).  This file repeats it for a parameter `κ ∈ Pa`,
`Pa` finite-dimensional:

* `p1nf4_jm`, `p1nf4_mt`, `p1nf4_contDiffOn_mt`: the joint transitions through `Nf(κ, ·)`;
* `p1nf4_tube`, `p1nf4_K`, `p1nf4_isCompact_K`: uniform compact sets of the pieces near `κ₀`;
* `p1nf4_exists_Ψ`, `p1nf4_cond`: a jointly smooth extension of the transitions;
* `p1nf4_a`, `p1nf4_contDiff_χa`, `p1nf4_χa_supp`, `p1nf4_χa_eq`: the coefficients;
* `p1nf4_fam`, **`p1nf4_fam_isScFam`**, **`p1nf4_fam_isRep`**: the family on the blocks;
* **`p1nf4_exists_blockFam`**: near every `κ₀ ∈ Λ` a family of sc-operators of the blocks in the
  class `IsScFam n` for every `n`, mapping the representatives of `η` to those of `η ∘ N_κ`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Reparam255
open GWMemoir.Neck (IsScFam isScFam_const)

noncomputable section

namespace GWMemoir

variable {Pa : Type} [NormedAddCommGroup Pa] [NormedSpace ℝ Pa] [FiniteDimensional ℝ Pa]

/-! ## 1. The joint transitions -/

section Joint

variable {m : ℕ} {X : NodalSurface m} (hT : ChartsOnto X)
variable {Λ : Set Pa} {Nf : Pa × X.S → X.S}

variable (Nf) in
/-- `(κ, p) ↦ Nf (κ, discPt_z p)`. -/
def p1nf4_jm (z : X.S) (ε : ℝ) (q : Pa × (ℝ × ℝ)) : X.S := Nf (q.1, X.discPt z ε q.2)

variable (Nf) in
/-- **The joint transition** `(κ, p) ↦ stripPt_{z'} (Nf (κ, discPt_z p))`. -/
def p1nf4_mt (z : X.S) (ε : ℝ) (z' : X.S) (ε' : ℝ) (q : Pa × (ℝ × ℝ)) : ℝ × ℝ :=
  stripPt z' ε' (p1nf4_jm Nf z ε q)

variable (Λ Nf) in
/-- Its domain. -/
def p1nf4_U (z : X.S) (ε : ℝ) (z' : X.S) : Set (Pa × (ℝ × ℝ)) :=
  (Λ ×ˢ univ) ∩ p1nf4_jm Nf z ε ⁻¹' (extChartAt 𝓘(ℝ, E2) z').source

variable (Λ Nf) in
/-- The points sent into the disc of `(z', ε')`. -/
def p1nf4_U' (z : X.S) (ε : ℝ) (z' : X.S) (ε' : ℝ) : Set (Pa × (ℝ × ℝ)) :=
  (Λ ×ˢ univ) ∩ p1nf4_jm Nf z ε ⁻¹' discSet z' ε'

variable (hNf : ∀ κ ∈ Λ, ∀ y, ContMDiffAt (𝓘(ℝ, Pa).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ Nf (κ, y))

include hT hNf in
lemma p1nf4_jm_contMDiffAt (z : X.S) (ε : ℝ) {q : Pa × (ℝ × ℝ)} (hq : q.1 ∈ Λ) :
    ContMDiffAt 𝓘(ℝ, Pa × (ℝ × ℝ)) 𝓘(ℝ, E2) ∞ (p1nf4_jm Nf z ε) q := by
  have h1 : ContMDiffAt 𝓘(ℝ, Pa × (ℝ × ℝ)) (𝓘(ℝ, Pa).prod 𝓘(ℝ, E2)) ∞
      (fun q : Pa × (ℝ × ℝ) => (q.1, X.discPt z ε q.2)) q :=
    (contDiff_fst.contMDiff.contMDiffAt).prodMk
      ((contMDiff_discPt hT z ε).contMDiffAt.comp q contDiff_snd.contMDiff.contMDiffAt)
  exact (hNf q.1 hq _).comp q h1

include hT hNf in
lemma p1nf4_jm_continuousOn (z : X.S) (ε : ℝ) {s : Set (Pa × (ℝ × ℝ))} (hs : ∀ q ∈ s, q.1 ∈ Λ) :
    ContinuousOn (p1nf4_jm Nf z ε) s := fun q hq =>
  (p1nf4_jm_contMDiffAt hT hNf z ε (hs q hq)).continuousAt.continuousWithinAt

variable (hΛ : IsOpen Λ)

include hT hNf hΛ in
lemma p1nf4_isOpen_U (z : X.S) (ε : ℝ) (z' : X.S) : IsOpen (p1nf4_U Λ Nf z ε z') :=
  (p1nf4_jm_continuousOn hT hNf z ε fun _ hq => hq.1).isOpen_inter_preimage
    (hΛ.prod isOpen_univ) (isOpen_extChartAt_source z')

include hT hNf hΛ in
lemma p1nf4_isOpen_U' (z : X.S) (ε : ℝ) (z' : X.S) (ε' : ℝ) : IsOpen (p1nf4_U' Λ Nf z ε z' ε') :=
  (p1nf4_jm_continuousOn hT hNf z ε fun _ hq => hq.1).isOpen_inter_preimage
    (hΛ.prod isOpen_univ) (isOpen_discSet z' ε')

lemma p1nf4_U'_sub (z : X.S) (ε : ℝ) (z' : X.S) (ε' : ℝ) :
    p1nf4_U' Λ Nf z ε z' ε' ⊆ p1nf4_U Λ Nf z ε z' := fun _ hq => ⟨hq.1, hq.2.1⟩

include hT hNf in
lemma p1nf4_contDiffOn_mt (z : X.S) (ε : ℝ) (z' : X.S) (ε' : ℝ) :
    ContDiffOn ℝ ∞ (p1nf4_mt Nf z ε z' ε') (p1nf4_U Λ Nf z ε z') := by
  have h2 : ContMDiffOn 𝓘(ℝ, Pa × (ℝ × ℝ)) 𝓘(ℝ, E2) ∞
      (fun q => extChartAt 𝓘(ℝ, E2) z' (p1nf4_jm Nf z ε q)) (p1nf4_U Λ Nf z ε z') :=
    (contMDiffOn_extChartAt (x := z')).comp
      (fun q hq => (p1nf4_jm_contMDiffAt hT hNf z ε hq.1.1).contMDiffWithinAt)
      fun q hq => by rw [← extChartAt_source 𝓘(ℝ, E2)]; exact hq.2
  exact (contDiff_placeInv z' ε').comp_contDiffOn (contMDiffOn_iff_contDiffOn.1 h2)

lemma p1nf4_mt_mem_discD {z : X.S} {ε : ℝ} {z' : X.S} {ε' : ℝ} {q : Pa × (ℝ × ℝ)}
    (hq : q ∈ p1nf4_U' Λ Nf z ε z' ε') : p1nf4_mt Nf z ε z' ε' q ∈ discD :=
  hq.2.2

end Joint

/-! ## 2. Uniform compact sets -/

section Tube

variable {m : ℕ} {X : NodalSurface m} (hT : ChartsOnto X)
variable {Λ : Set Pa} (hΛ : IsOpen Λ) {Nf : Pa × X.S → X.S}
  (hNf : ∀ κ ∈ Λ, ∀ y, ContMDiffAt (𝓘(ℝ, Pa).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ Nf (κ, y))

include hT hΛ hNf in
/-- **The tube lemma for the pieces**: near `κ₀`, a point of the closed disc sent by `N_{κ'}`
into `T_j` is sent by every `N_κ` into the open set `D_j ⊇ T_j`. -/
theorem p1nf4_tube {ι ι' : Type} [Finite ι] [Finite ι'] (c : ι → X.S) (e : ι → ℝ)
    (T D : ι' → Set X.S) (hTc : ∀ j, IsClosed (T j)) (hD : ∀ j, IsOpen (D j))
    (hTD : ∀ j, T j ⊆ D j) {κ₀ : Pa} (hκ₀ : κ₀ ∈ Λ) :
    ∃ r > 0, Metric.closedBall κ₀ r ⊆ Λ ∧ ∀ i j, ∀ κ ∈ Metric.closedBall κ₀ r,
      ∀ κ' ∈ Metric.closedBall κ₀ r, ∀ p ∈ closedDisc,
        p1nf4_jm Nf (c i) (e i) (κ', p) ∈ T j → p1nf4_jm Nf (c i) (e i) (κ, p) ∈ D j := by
  have hev : ∀ i j, ∀ p ∈ closedDisc, ∀ᶠ w : (Pa × Pa) × (ℝ × ℝ) in 𝓝 ((κ₀, κ₀), p),
      (p1nf4_jm Nf (c i) (e i) (w.1.2, w.2) ∈ T j →
        p1nf4_jm Nf (c i) (e i) (w.1.1, w.2) ∈ D j) := by
    intro i j p _
    have hjm : ContinuousAt (p1nf4_jm Nf (c i) (e i)) (κ₀, p) :=
      (p1nf4_jm_contMDiffAt hT hNf (c i) (e i) (q := (κ₀, p)) hκ₀).continuousAt
    have hc1 : ContinuousAt (fun w : (Pa × Pa) × (ℝ × ℝ) => p1nf4_jm Nf (c i) (e i) (w.1.1, w.2))
        ((κ₀, κ₀), p) :=
      ContinuousAt.comp (x := ((κ₀, κ₀), p))
        (f := fun w : (Pa × Pa) × (ℝ × ℝ) => (w.1.1, w.2)) hjm
        ((continuous_fst.comp continuous_fst).prodMk continuous_snd).continuousAt
    have hc2 : ContinuousAt (fun w : (Pa × Pa) × (ℝ × ℝ) => p1nf4_jm Nf (c i) (e i) (w.1.2, w.2))
        ((κ₀, κ₀), p) :=
      ContinuousAt.comp (x := ((κ₀, κ₀), p))
        (f := fun w : (Pa × Pa) × (ℝ × ℝ) => (w.1.2, w.2)) hjm
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd).continuousAt
    by_cases h : p1nf4_jm Nf (c i) (e i) (κ₀, p) ∈ T j
    · filter_upwards [hc1.preimage_mem_nhds ((hD j).mem_nhds (hTD j h))] with w hw _ using hw
    · filter_upwards [hc2.preimage_mem_nhds ((hTc j).isOpen_compl.mem_nhds h)] with w hw h'
      exact absurd h' hw
  have hall : ∀ᶠ w : Pa × Pa in 𝓝 (κ₀, κ₀), w.1 ∈ Λ ∧ ∀ i j, ∀ p ∈ closedDisc,
      (p1nf4_jm Nf (c i) (e i) (w.2, p) ∈ T j → p1nf4_jm Nf (c i) (e i) (w.1, p) ∈ D j) := by
    have h1 : ∀ᶠ w : Pa × Pa in 𝓝 (κ₀, κ₀), w.1 ∈ Λ :=
      continuous_fst.continuousAt.preimage_mem_nhds (hΛ.mem_nhds hκ₀)
    refine h1.and ?_
    exact eventually_all.2 fun i => eventually_all.2 fun j =>
      isCompact_closedDisc.eventually_forall_of_forall_eventually
        (P := fun (w : Pa × Pa) (p : ℝ × ℝ) => p1nf4_jm Nf (c i) (e i) (w.2, p) ∈ T j →
          p1nf4_jm Nf (c i) (e i) (w.1, p) ∈ D j) (hev i j)
  obtain ⟨ε, hε, hεs⟩ := Metric.eventually_nhds_iff.1 hall
  have hd : ∀ κ ∈ Metric.closedBall κ₀ (ε / 2), ∀ κ' ∈ Metric.closedBall κ₀ (ε / 2),
      dist (κ, κ') (κ₀, κ₀) < ε := fun κ hκ κ' hκ' => by
    rw [Prod.dist_eq]
    exact max_lt (by linarith [Metric.mem_closedBall.1 hκ])
      (by linarith [Metric.mem_closedBall.1 hκ'])
  exact ⟨ε / 2, half_pos hε, fun κ hκ => (hεs (hd κ hκ κ hκ)).1,
    fun i j κ hκ κ' hκ' p hp h => (hεs (hd κ hκ κ' hκ')).2 i j p hp h⟩

variable (Nf) in
/-- **The uniform compact set of a piece**: the points of the closed disc sent into `T` by some
`N_{κ'}`, `κ' ∈ B̄(κ₀, r)`. -/
def p1nf4_K (κ₀ : Pa) (r : ℝ) (z : X.S) (ε : ℝ) (T : Set X.S) : Set (ℝ × ℝ) :=
  Prod.snd '' ((Metric.closedBall κ₀ r ×ˢ closedDisc) ∩ p1nf4_jm Nf z ε ⁻¹' T)

include hT hNf in
lemma p1nf4_isCompact_K {κ₀ : Pa} {r : ℝ} (hr : Metric.closedBall κ₀ r ⊆ Λ) (z : X.S) (ε : ℝ)
    {T : Set X.S} (hTc : IsClosed T) : IsCompact (p1nf4_K Nf κ₀ r z ε T) := by
  have hc : IsCompact (Metric.closedBall κ₀ r ×ˢ closedDisc) :=
    (isCompact_closedBall κ₀ r).prod isCompact_closedDisc
  exact (hc.of_isClosed_subset ((p1nf4_jm_continuousOn hT hNf z ε fun q hq =>
    hr hq.1).preimage_isClosed_of_isClosed (Metric.isClosed_closedBall.prod
      isCompact_closedDisc.isClosed) hTc) inter_subset_left).image continuous_snd

lemma p1nf4_K_sub {κ₀ : Pa} {r : ℝ} {z : X.S} {ε : ℝ} {T : Set X.S} :
    p1nf4_K Nf κ₀ r z ε T ⊆ closedDisc := by
  rintro _ ⟨q, ⟨⟨_, hq⟩, _⟩, rfl⟩
  exact hq

lemma p1nf4_mem_K {κ₀ : Pa} {r : ℝ} {z : X.S} {ε : ℝ} {T : Set X.S} {κ' : Pa}
    (hκ' : κ' ∈ Metric.closedBall κ₀ r) {p : ℝ × ℝ} (hp : p ∈ closedDisc)
    (h : p1nf4_jm Nf z ε (κ', p) ∈ T) : p ∈ p1nf4_K Nf κ₀ r z ε T :=
  ⟨(κ', p), ⟨⟨hκ', hp⟩, h⟩, rfl⟩

lemma p1nf4_K_tube {κ₀ : Pa} {r : ℝ} {z : X.S} {ε : ℝ} {T D : Set X.S}
    (htube : ∀ κ ∈ Metric.closedBall κ₀ r, ∀ κ' ∈ Metric.closedBall κ₀ r, ∀ p ∈ closedDisc,
      p1nf4_jm Nf z ε (κ', p) ∈ T → p1nf4_jm Nf z ε (κ, p) ∈ D)
    {κ : Pa} (hκ : κ ∈ Metric.closedBall κ₀ r) {p : ℝ × ℝ} (hp : p ∈ p1nf4_K Nf κ₀ r z ε T) :
    p1nf4_jm Nf z ε (κ, p) ∈ D := by
  obtain ⟨⟨κ', p⟩, ⟨⟨hκ', hp'⟩, h⟩, rfl⟩ := hp
  exact htube κ hκ κ' hκ' p hp' h

end Tube

/-! ## 3. The smooth extension of the transitions -/

section Ext

variable {m : ℕ} {X : NodalSurface m} (hT : ChartsOnto X)
variable {Λ : Set Pa} (hΛ : IsOpen Λ) {Nf : Pa × X.S → X.S}
  (hNf : ∀ κ ∈ Λ, ∀ y, ContMDiffAt (𝓘(ℝ, Pa).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ Nf (κ, y))

include hT hΛ hNf in
/-- **A jointly smooth `Ψ` which agrees with the transitions near a compact `C ⊆ U'`.** -/
theorem p1nf4_exists_Ψ (z : X.S) (ε : ℝ) (z' : X.S) (ε' : ℝ) {C : Set (Pa × (ℝ × ℝ))}
    (hC : IsCompact C) (hCU : C ⊆ p1nf4_U' Λ Nf z ε z' ε') :
    ∃ Ψ : Pa × (ℝ × ℝ) → ℝ × ℝ, ContDiff ℝ ∞ Ψ ∧ ∃ O : Set (Pa × (ℝ × ℝ)), IsOpen O ∧ C ⊆ O ∧
      O ⊆ p1nf4_U' Λ Nf z ε z' ε' ∧ ∀ q ∈ O, Ψ q = p1nf4_mt Nf z ε z' ε' q := by
  set V := p1nf4_U' Λ Nf z ε z' ε'
  have hVo : IsOpen V := p1nf4_isOpen_U' hT hNf hΛ z ε z' ε'
  obtain ⟨χ, h0, h1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    𝓘(ℝ, Pa × (ℝ × ℝ)) (n := ⊤) hVo.isClosed_compl hC.isClosed
    (disjoint_compl_left_iff_subset.2 hCU)
  obtain ⟨O, hOo, hVO, hO⟩ := eventually_nhdsSet_iff_exists.1 h0
  obtain ⟨O', hO'o, hKO', hO'⟩ := eventually_nhdsSet_iff_exists.1 h1
  have hχ : ContDiff ℝ ∞ (χ : Pa × (ℝ × ℝ) → ℝ) := contMDiff_iff_contDiff.1 χ.contMDiff
  refine ⟨fun q => χ q • p1nf4_mt Nf z ε z' ε' q, ?_, O' ∩ V, hO'o.inter hVo,
    fun q hq => ⟨hKO' hq, hCU hq⟩, inter_subset_right, fun q hq => by simp [hO' q hq.1]⟩
  refine t4r4_contDiff_of_open_cover hVo hOo (fun q => ?_) ?_ fun q hq => by simp [hO q hq]
  · by_cases h : q ∈ V
    · exact Or.inl h
    · exact Or.inr (hVO h)
  · exact hχ.contDiffOn.smul ((p1nf4_contDiffOn_mt hT hNf z ε z' ε').mono (p1nf4_U'_sub z ε z' ε'))

variable {N : Pa → Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S X.S ∞}
  (hN : ∀ κ ∈ Λ, ∀ y, N κ y = Nf (κ, y))

include hN in
lemma p1nf4_mt_eq {z : X.S} {ε : ℝ} {z' : X.S} {ε' : ℝ} {q : Pa × (ℝ × ℝ)} (hq : q.1 ∈ Λ) :
    p1nf4_mt Nf z ε z' ε' q = mtrans (N q.1) z ε z' ε' q.2 := by
  simp only [p1nf4_mt, p1nf4_jm, mtrans, hN q.1 hq]

include hN in
lemma p1nf4_mem_mtDom {z : X.S} {ε : ℝ} {z' : X.S} {ε' : ℝ} {q : Pa × (ℝ × ℝ)}
    (hq : q ∈ p1nf4_U' Λ Nf z ε z' ε') : q.2 ∈ mtDom (N q.1) z ε z' := by
  change N q.1 (X.discPt z ε q.2) ∈ (extChartAt 𝓘(ℝ, E2) z').source
  rw [hN q.1 hq.1.1]
  exact hq.2.1

include hT hN in
/-- **`Ψ(κ, ·)` is a change of disc charts on `K`** when `{κ} × K` lies in the open set where `Ψ`
agrees with the transitions through `N_κ`. -/
theorem p1nf4_cond {z : X.S} {ε : ℝ} {z' : X.S} {ε' : ℝ} (hε : ε ≠ 0) (hε' : ε' ≠ 0)
    {K : Set (ℝ × ℝ)} {Ψ : Pa × (ℝ × ℝ) → ℝ × ℝ} (hΨ : ContDiff ℝ ∞ Ψ) {O : Set (Pa × (ℝ × ℝ))}
    (hO : IsOpen O) (hOU : O ⊆ p1nf4_U' Λ Nf z ε z' ε')
    (hΨO : ∀ q ∈ O, Ψ q = p1nf4_mt Nf z ε z' ε' q) {κ : Pa} (hK : ∀ p ∈ K, (κ, p) ∈ O) :
    rp255_Cond K fun x => Ψ (κ, x) := by
  have heq : ∀ p ∈ K, Ψ (κ, p) = mtrans (N κ) z ε z' ε' p := fun p hp => by
    rw [hΨO _ (hK p hp), p1nf4_mt_eq hN (hOU (hK p hp)).1.1]
  have hdom : ∀ p ∈ K, p ∈ mtDom (N κ) z ε z' := fun p hp =>
    p1nf4_mem_mtDom hN (q := (κ, p)) (hOU (hK p hp))
  refine ⟨rp255_contDiff_slice hΨ κ, fun p hp p' hp' h => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · dsimp only at h
    rw [heq p hp, heq p' hp'] at h
    exact injOn_mtrans hT hε hε' (hdom p hp) (hdom p' hp') h
  · have hev : (fun x => Ψ (κ, x)) =ᶠ[𝓝 p] mtrans (N κ) z ε z' ε' := by
      have hmem : {x : ℝ × ℝ | (κ, x) ∈ O} ∈ 𝓝 p :=
        (hO.preimage (continuous_const.prodMk continuous_id)).mem_nhds (hK p hp)
      filter_upwards [hmem] with x hx
      rw [hΨO _ hx, p1nf4_mt_eq hN (hOU hx).1.1]
    rw [hev.fderiv_eq]
    exact det_mtrans_ne hT hε hε' (hdom p hp)
  · change Ψ (κ, p) ∈ openStrip
    rw [hΨO _ (hK p hp)]
    exact discD_sub (p1nf4_mt_mem_discD (hOU (hK p hp)))

end Ext



/-! ## 4. The coefficients -/

section Coef

variable {m : ℕ} {X : NodalSurface m} (hT : ChartsOnto X)
variable {Λ : Set Pa} (hΛ : IsOpen Λ) {Nf : Pa × X.S → X.S}
  (hNf : ∀ κ ∈ Λ, ∀ y, ContMDiffAt (𝓘(ℝ, Pa).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ Nf (κ, y))

variable (Nf) in
/-- The coefficient `discCut · (ρ ∘ Nf ∘ discPt_z) / (discCut ∘ mt)` jointly in `(κ, p)`. -/
def p1nf4_a (ρ : X.S → ℝ) (z : X.S) (ε : ℝ) (z' : X.S) (ε' : ℝ) (q : Pa × (ℝ × ℝ)) : ℝ :=
  discCut q.2 * ρ (p1nf4_jm Nf z ε q) / discCut (p1nf4_mt Nf z ε z' ε' q)

include hT hΛ hNf in
/-- **The coefficient times a cut-off in `κ` is smooth on `Pa × ℝ²`.** -/
theorem p1nf4_contDiff_χa {ρ : C^∞⟮𝓘(ℝ, E2), X.S; 𝓘(ℝ), ℝ⟯} {z : X.S} {ε : ℝ} {z' : X.S}
    {ε' : ℝ} {χ : Pa → ℝ} (hχ : ContDiff ℝ ∞ χ) {κ₀ : Pa} {r : ℝ}
    (hχs : tsupport χ ⊆ Metric.closedBall κ₀ r) (hr : Metric.closedBall κ₀ r ⊆ Λ)
    (htube : ∀ κ ∈ Metric.closedBall κ₀ r, ∀ κ' ∈ Metric.closedBall κ₀ r, ∀ p ∈ closedDisc,
      p1nf4_jm Nf z ε (κ', p) ∈ tsupport ρ → p1nf4_jm Nf z ε (κ, p) ∈ discSet z' ε') :
    ContDiff ℝ ∞ fun q : Pa × (ℝ × ℝ) => χ q.1 * p1nf4_a Nf ρ z ε z' ε' q := by
  set V := p1nf4_U' Λ Nf z ε z' ε'
  have hVo : IsOpen V := p1nf4_isOpen_U' hT hNf hΛ z ε z' ε'
  set Z := (tsupport χ ×ˢ closedDisc) ∩ p1nf4_jm Nf z ε ⁻¹' tsupport (ρ : X.S → ℝ)
  have hZ : IsClosed Z :=
    (p1nf4_jm_continuousOn hT hNf z ε fun q hq => hr (hχs hq.1)).preimage_isClosed_of_isClosed
      ((isClosed_tsupport χ).prod isCompact_closedDisc.isClosed) (isClosed_tsupport _)
  refine t4r4_contDiff_of_open_cover hVo hZ.isOpen_compl (fun q => ?_) ?_ fun q hq => ?_
  · by_cases hq : q ∈ Z
    · exact Or.inl ⟨⟨hr (hχs hq.1.1), mem_univ _⟩,
        htube q.1 (hχs hq.1.1) q.1 (hχs hq.1.1) q.2 hq.1.2 hq.2⟩
    · exact Or.inr hq
  · have hρjm : ContDiffOn ℝ ∞ (fun q => ρ (p1nf4_jm Nf z ε q)) V := fun q hq =>
      (contMDiffAt_iff_contDiffAt.1 (ρ.contMDiff.contMDiffAt.comp q
        (p1nf4_jm_contMDiffAt hT hNf z ε hq.1.1))).contDiffWithinAt
    exact (hχ.comp contDiff_fst).contDiffOn.mul
      ((((contDiff_discCut.comp contDiff_snd).contDiffOn.mul hρjm).div
        (contDiff_discCut.comp_contDiffOn ((p1nf4_contDiffOn_mt hT hNf z ε z' ε').mono
          (p1nf4_U'_sub z ε z' ε'))) fun q hq => (discCut_pos (p1nf4_mt_mem_discD hq)).ne'))
  · by_cases h1 : q.1 ∈ tsupport χ
    · by_cases h2 : q.2 ∈ closedDisc
      · have h3 : p1nf4_jm Nf z ε q ∉ tsupport (ρ : X.S → ℝ) := fun h => hq ⟨⟨h1, h2⟩, h⟩
        simp [p1nf4_a, image_eq_zero_of_notMem_tsupport h3]
      · simp [p1nf4_a, discCut_eq_zero h2]
    · simp [image_eq_zero_of_notMem_tsupport h1]

/-- **The coefficient times the cut-off vanishes off the uniform compact set.** -/
lemma p1nf4_χa_supp {ρ : X.S → ℝ} {z : X.S} {ε : ℝ} {z' : X.S} {ε' : ℝ} {χ : Pa → ℝ} {κ₀ : Pa}
    {r : ℝ} (hχs : tsupport χ ⊆ Metric.closedBall κ₀ r) (q : Pa × (ℝ × ℝ))
    (hq : q.2 ∉ p1nf4_K Nf κ₀ r z ε (tsupport ρ)) : χ q.1 * p1nf4_a Nf ρ z ε z' ε' q = 0 := by
  by_cases h1 : χ q.1 = 0
  · rw [h1, zero_mul]
  by_cases h2 : q.2 ∈ closedDisc
  · have h3 : p1nf4_jm Nf z ε q ∉ tsupport ρ := fun h =>
      hq (p1nf4_mem_K (hχs (subset_tsupport _ h1)) h2 h)
    simp [p1nf4_a, image_eq_zero_of_notMem_tsupport h3]
  · simp [p1nf4_a, discCut_eq_zero h2]

variable {N : Pa → Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S X.S ∞}
  (hN : ∀ κ ∈ Λ, ∀ y, N κ y = Nf (κ, y))

include hN in
/-- Where `χ = 1` the coefficient is `mCoef` of `N_κ`. -/
lemma p1nf4_χa_eq {ρ : X.S → ℝ} {z : X.S} {ε : ℝ} {z' : X.S} {ε' : ℝ} {χ : Pa → ℝ} {κ : Pa}
    (hκ : κ ∈ Λ) (h1 : χ κ = 1) :
    (fun x => χ κ * p1nf4_a Nf ρ z ε z' ε' (κ, x)) = mCoef (N κ) ρ z ε z' ε' := by
  funext x
  rw [h1, one_mul, p1nf4_a, p1nf4_mt_eq hN (q := (κ, x)) hκ, mCoef]
  simp only [p1nf4_jm, hN κ hκ]

end Coef


/-! ## 5. The family on the blocks -/

section Fam

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} {u : X.S → Q} (A : SectionAtlas (E := E) X u)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {K : Fin A.nd → Fin A.nd → Set (ℝ × ℝ)} (hK : ∀ i j, IsCompact (K i j))
  (hKs : ∀ i j, K i j ⊆ openStrip) (b : SIx A → SIx A → Pa × (ℝ × ℝ) → ℝ)
  (Ψ : Fin A.nd → Fin A.nd → Pa × (ℝ × ℝ) → ℝ × ℝ)

/-- One term `ι_o ∘ rp255_core(b_{o,t}, Ψ_{o,t})(κ) ∘ π_t`. -/
def p1nf4_G (ot : SIx A × SIx A) (κ : Pa) :
    ScOperator (blocks A δ h0 hmono) (blocks A δ h0 hmono) :=
  (t4r4_injB δ h0 hmono ot.1).comp
    ((rp255_core (hK ot.1.1 ot.2.1) (hKs ot.1.1 ot.2.1) 3 δ h0 hmono (b ot.1 ot.2)
      (Ψ ot.1.1 ot.2.1) κ).comp (t4r4_projB δ h0 hmono ot.2))

/-- **The family `κ ↦ ∑_{o,t} ι_o ∘ rp255_core(b_{o,t}, Ψ_{o,t})(κ) ∘ π_t` on the blocks.** -/
def p1nf4_fam (κ : Pa) : ScOperator (blocks A δ h0 hmono) (blocks A δ h0 hmono) :=
  t4r4_sumOp (Fintype.card (SIx A × SIx A)) fun k =>
    p1nf4_G A δ h0 hmono hK hKs b Ψ ((Fintype.equivFin (SIx A × SIx A)).symm k) κ

lemma p1nf4_fam_apply (κ : Pa) (v : (blocks A δ h0 hmono) 0) (o : SIx A) :
    (p1nf4_fam A δ h0 hmono hK hKs b Ψ κ 0 v).1 o =
      ∑ t, rp255_core (hK o.1 t.1) (hKs o.1 t.1) 3 δ h0 hmono (b o t) (Ψ o.1 t.1) κ 0 (v.1 t) := by
  change t4r4_projB δ h0 hmono o 0 (p1nf4_fam A δ h0 hmono hK hKs b Ψ κ 0 v) = _
  rw [p1nf4_fam, t4r4_sumOp_apply, map_sum, Equiv.sum_comp (Fintype.equivFin (SIx A × SIx A)).symm
    (fun ot => t4r4_projB δ h0 hmono o 0 (p1nf4_G A δ h0 hmono hK hKs b Ψ ot κ 0 v)),
    Fintype.sum_prod_type]
  have e : ∀ o' t, t4r4_projB δ h0 hmono o 0 (p1nf4_G A δ h0 hmono hK hKs b Ψ (o', t) κ 0 v) =
      (Pi.single o' (rp255_core (hK o'.1 t.1) (hKs o'.1 t.1) 3 δ h0 hmono (b o' t) (Ψ o'.1 t.1) κ
        0 (v.1 t)) : ∀ _ : SIx A, (Neck.Zs δ h0 hmono 3) 0) o := fun o' t => rfl
  simp only [e, Pi.single_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_ite_eq]
  simp


/-- **The family is in the class `IsScFam n`** on `B` when every term satisfies the hypotheses
of Theorem 2.55 there. -/
theorem p1nf4_fam_isScFam {B : Set Pa}
    (hyp : ∀ o t, rp255_Hyp (K o.1 t.1) B (b o t) (Ψ o.1 t.1)) (n : ℕ) :
    IsScFam n Pa (blocks A δ h0 hmono) (blocks A δ h0 hmono) B
      (p1nf4_fam A δ h0 hmono hK hKs b Ψ) :=
  t4r4_isScFam_sum n _ fun _ =>
    (rp255_isScFam (hK _ _) (hKs _ _) 3 δ h0 hmono n (hyp _ _)).sandwich _ _

variable {A δ h0 hmono hK hKs b Ψ}
variable (hT : ChartsOnto X) {q : Q} (hu : ∀ x, u x = q)
  {ρ : SmoothPartitionOfUnity (Fin A.nd) 𝓘(ℝ, E2) X.S univ}
  (hρ : ∀ j, tsupport (ρ j) ⊆ discSet (A.center j) (A.ε j))

include hT hu hρ in
/-- **At a parameter where `b(κ, ·) = aComp` and `Ψ(κ, ·)` is the transition on the pieces, the
family maps the representatives of `η` to those of `η ∘ N`.** -/
theorem p1nf4_fam_isRep (hnn : IsEmpty (Fin A.nn)) {Nκ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S X.S ∞}
    {κ : Pa} (hb : ∀ o t, ContDiff ℝ ∞ (fun x => b o t (κ, x)) ∧
      tsupport (fun x => b o t (κ, x)) ⊆ K o.1 t.1)
    (hcond : ∀ i j, rp255_Cond (K i j) fun x => Ψ i j (κ, x))
    (hbeq : ∀ o t, (fun x => b o t (κ, x)) = aComp Nκ A (fun j => ρ j) o t)
    (hsub : ∀ i j, pieceK ((ρ j : X.S → ℝ) ∘ Nκ) (A.center i) (A.ε i) ⊆ K i j)
    (hψ : ∀ i j, ∀ p ∈ pieceK ((ρ j : X.S → ℝ) ∘ Nκ) (A.center i) (A.ε i),
      Ψ i j (κ, p) = mtrans Nκ (A.center i) (A.ε i) (A.center j) (A.ε j) p)
    {η : Section E X} {v : (blocks A δ h0 hmono) 0} (hv : IsRep η v) :
    IsRep (A := A) (η ∘ Nκ) (p1nf4_fam A δ h0 hmono hK hKs b Ψ κ 0 v) := by
  refine ⟨fun i k => ?_, fun j => isEmptyElim j⟩
  let D' : Fin A.nd → Fin A.nd → ChartChange := fun i j =>
    { K := pieceK ((ρ j : X.S → ℝ) ∘ Nκ) (A.center i) (A.ε i)
      ψ := fun x => Ψ i j (κ, x)
      isCompact := isCompact_pieceK hT _ _ _
      sub := fun p hp => closedDisc_sub hp.1
      smooth := (hcond i j).1
      injOn := (hcond i j).2.1.mono (hsub i j)
      det_ne := fun p hp => (hcond i j).2.2.1 p (hsub i j hp)
      mapsTo := (hcond i j).2.2.2.mono_left (hsub i j) }
  have hd := Neck.δ_nonneg δ h0 hmono 0
  have hval : (H.val (discBlock (p1nf4_fam A δ h0 hmono hK hKs b Ψ κ 0 v) i k) :
      ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => ∑ t, (valCLM (3 + 0) hd
        (rp255_core (hK i t.1) (hKs i t.1) 3 δ h0 hmono (b (i, k) t) (Ψ i t.1) κ 0 (v.1 t)) :
          ℝ × ℝ → ℝ) x := by
    have e : valCLM (3 + 0) hd ((p1nf4_fam A δ h0 hmono hK hKs b Ψ κ 0 v).1 (i, k)) =
        ∑ t, valCLM (3 + 0) hd (rp255_core (hK i t.1) (hKs i t.1) 3 δ h0 hmono (b (i, k) t)
          (Ψ i t.1) κ 0 (v.1 t)) := by
      rw [p1nf4_fam_apply]
      exact map_sum (valCLM (3 + 0) hd) _ _
    change (valCLM (3 + 0) hd ((p1nf4_fam A δ h0 hmono hK hKs b Ψ κ 0 v).1 (i, k)) :
      ℝ × ℝ → ℝ) =ᵐ[cyl] _
    rw [e]
    exact Lp.coeFn_fun_finsetSum _ _
  have h2 : ∀ t : SIx A, (valCLM (3 + 0) hd
      (rp255_core (hK i t.1) (hKs i t.1) 3 δ h0 hmono (b (i, k) t) (Ψ i t.1) κ 0 (v.1 t)) :
        ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
          b (i, k) t (κ, x) * valCLM (3 + 0) hd (v.1 t) (Ψ i t.1 (κ, x)) :=
    fun t => rp255_coeFn_opH (hK i t.1) (hKs i t.1) (K := K i t.1) ⟨hb (i, k) t, hcond i t.1⟩
      hd hd (v.1 t)
  have h3 : ∀ t : SIx A, (fun x => b (i, k) t (κ, x) * valCLM (3 + 0) hd (v.1 t) (Ψ i t.1 (κ, x)))
      =ᵐ[cyl] fun x => b (i, k) t (κ, x) * discRep A t.1 t.2 η (Ψ i t.1 (κ, x)) :=
    fun t => ChartChange.comp_congr (D := rp255_cc (hK i t.1) (hKs i t.1) (hcond i t.1))
      (hb (i, k) t).2 (hv.1 t.1 t.2)
  filter_upwards [hval, ae_all_iff.2 h2, ae_all_iff.2 h3] with x hx1 hx2 hx3
  rw [hx1]
  have hsum := comp_piece_sum hT hu hρ (D := D') (fun i j => rfl) (fun i j p hp => hψ i j p hp)
    i k η x
  rw [← hsum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [hx2 t, hx3 t, ← hbeq (i, k) t]

end Fam



/-! ## 6. The family on the blocks near `κ₀` -/

section Blocks

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} (hX : X.nodes = ∅) (hT : ChartsOnto X) {q : Q}
  {u : X.S → Q} (hu : ∀ x, u x = q)
variable {Λ : Set Pa} (hΛ : IsOpen Λ) {Nf : Pa × X.S → X.S}
  (hNf : ∀ κ ∈ Λ, ∀ y, ContMDiffAt (𝓘(ℝ, Pa).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ Nf (κ, y))
  {N : Pa → Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S X.S ∞} (hN : ∀ κ ∈ Λ, ∀ y, N κ y = Nf (κ, y))

variable (Nf) in
/-- The coefficients `χ(κ) · aComp_κ` jointly in `(κ, p)`. -/
def p1nf4_b (A : SectionAtlas (E := E) X u) (χ : Pa → ℝ) (ρ : Fin A.nd → X.S → ℝ) (o t : SIx A)
    (q : Pa × (ℝ × ℝ)) : ℝ :=
  if o.2 = t.2 then χ q.1 * p1nf4_a Nf (ρ t.1) (A.center o.1) (A.ε o.1) (A.center t.1) (A.ε t.1) q
  else 0

include hX hT hu hΛ hNf hN in
/-- **The family form of Theorem 2.55 on the blocks**: near every `κ₀ ∈ Λ`, a family of
sc-operators of the blocks in the class `IsScFam n` for every `n`, mapping the representatives
of `η` to those of `η ∘ N_κ`. -/
theorem p1nf4_exists_blockFam (A : SectionAtlas (E := E) X u) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
    (hmono : StrictMono δ) {κ₀ : Pa} (hκ₀ : κ₀ ∈ Λ) :
    ∃ B : Set Pa, IsOpen B ∧ κ₀ ∈ B ∧ B ⊆ Λ ∧
      ∃ F : Pa → ScOperator (blocks A δ h0 hmono) (blocks A δ h0 hmono),
        (∀ n, IsScFam n Pa (blocks A δ h0 hmono) (blocks A δ h0 hmono) B F) ∧
        ∀ κ ∈ B, ∀ (η : Section E X) (v : (blocks A δ h0 hmono) 0), IsRep η v →
          IsRep (A := A) (η ∘ N κ) (F κ 0 v) := by
  obtain ⟨ρ, hρ⟩ := exists_partition hX hT A
  have hρ' : ∀ j, tsupport (ρ j) ⊆ discSet (A.center j) (A.ε j) := hρ
  obtain ⟨r, hr, hrΛ, htube⟩ := p1nf4_tube hT hΛ hNf A.center A.ε
    (fun j => tsupport (ρ j : X.S → ℝ)) (fun j => discSet (A.center j) (A.ε j))
    (fun _ => isClosed_tsupport _) (fun _ => isOpen_discSet _ _) hρ' hκ₀
  set K : Fin A.nd → Fin A.nd → Set (ℝ × ℝ) := fun i j =>
    p1nf4_K Nf κ₀ r (A.center i) (A.ε i) (tsupport (ρ j : X.S → ℝ)) with hKdef
  have hK : ∀ i j, IsCompact (K i j) := fun i j =>
    p1nf4_isCompact_K hT hNf hrΛ _ _ (isClosed_tsupport _)
  have hKs : ∀ i j, K i j ⊆ openStrip := fun i j => p1nf4_K_sub.trans closedDisc_sub
  have hC : ∀ i j, IsCompact (Metric.closedBall κ₀ r ×ˢ K i j) := fun i j =>
    (isCompact_closedBall κ₀ r).prod (hK i j)
  have hCU : ∀ i j, Metric.closedBall κ₀ r ×ˢ K i j ⊆
      p1nf4_U' Λ Nf (A.center i) (A.ε i) (A.center j) (A.ε j) := fun i j q hq =>
    ⟨⟨hrΛ hq.1, mem_univ _⟩, p1nf4_K_tube (htube i j) hq.1 hq.2⟩
  choose Ψ hΨ O hO hCO hOU hΨO using fun i j =>
    p1nf4_exists_Ψ hT hΛ hNf (A.center i) (A.ε i) (A.center j) (A.ε j) (hC i j) (hCU i j)
  -- the cut-off in `κ`
  let χ : ContDiffBump κ₀ := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hχ : ContDiff ℝ ∞ (χ : Pa → ℝ) := χ.contDiff
  have hχs : tsupport (χ : Pa → ℝ) ⊆ Metric.closedBall κ₀ r := by
    rw [χ.tsupport_eq]
    exact Metric.closedBall_subset_closedBall (by change r / 2 ≤ r; linarith)
  have hχ1 : ∀ κ ∈ Metric.ball κ₀ (r / 4), χ κ = 1 := fun κ hκ =>
    χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hκ)
  set B := Metric.ball κ₀ (r / 4) with hBdef
  have hBr : B ⊆ Metric.closedBall κ₀ r :=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))
  set b := p1nf4_b Nf A χ (fun j => ρ j) with hbdef
  have hyp : ∀ o t, rp255_Hyp (K o.1 t.1) B (b o t) (Ψ o.1 t.1) := fun o t =>
    { isOpen := Metric.isOpen_ball
      smooth_b := by
        by_cases h : o.2 = t.2
        · have e : b o t = fun q => χ q.1 * p1nf4_a Nf (ρ t.1) (A.center o.1) (A.ε o.1)
              (A.center t.1) (A.ε t.1) q := funext fun q => by simp only [hbdef, p1nf4_b, if_pos h]
          rw [e]
          exact p1nf4_contDiff_χa hT hΛ hNf hχ hχs hrΛ (htube o.1 t.1)
        · have e : b o t = fun _ => 0 := funext fun q => by simp only [hbdef, p1nf4_b, if_neg h]
          rw [e]
          exact contDiff_const
      supp_b := fun q hq => by
        simp only [hbdef, p1nf4_b]
        split_ifs
        · exact p1nf4_χa_supp hχs q hq
        · rfl
      smooth_Ψ := hΨ o.1 t.1
      cond := fun κ hκ => p1nf4_cond hT hN (A.ε_pos _).ne' (A.ε_pos _).ne' (hΨ _ _) (hO _ _)
        (hOU _ _) (hΨO _ _) fun p hp => hCO _ _ ⟨hBr hκ, hp⟩ }
  refine ⟨B, Metric.isOpen_ball, Metric.mem_ball_self (by positivity), hBr.trans hrΛ,
    p1nf4_fam A δ h0 hmono hK hKs b Ψ, fun n => p1nf4_fam_isScFam A δ h0 hmono hK hKs b Ψ hyp n,
    fun κ hκ η v hv => ?_⟩
  have hκΛ : κ ∈ Λ := hrΛ (hBr hκ)
  have hsub : ∀ i j, pieceK ((ρ j : X.S → ℝ) ∘ N κ) (A.center i) (A.ε i) ⊆ K i j :=
    fun i j p hp => by
      have h2 := hp.2
      rw [mem_preimage, tsupport_comp_N] at h2
      refine p1nf4_mem_K (hBr hκ) hp.1 ?_
      change Nf (κ, X.discPt (A.center i) (A.ε i) p) ∈ _
      rw [← hN κ hκΛ]
      exact h2
  refine p1nf4_fam_isRep hT hu hρ' (isEmpty_neck_of_nodes_empty hX A) (Nκ := N κ)
    (fun o t => ⟨rp255_contDiff_slice (hyp o t).smooth_b κ,
      rp255_tsupport_slice (hK _ _).isClosed (hyp o t).supp_b κ⟩)
    (fun i j => p1nf4_cond hT hN (A.ε_pos _).ne' (A.ε_pos _).ne' (hΨ _ _) (hO _ _) (hOU _ _)
      (hΨO _ _) fun p hp => hCO _ _ ⟨hBr hκ, hp⟩)
    (fun o t => ?_) hsub (fun i j p hp => ?_) hv
  · funext x
    simp only [hbdef, p1nf4_b, aComp]
    split_ifs
    · exact congrFun (p1nf4_χa_eq hN hκΛ (hχ1 κ hκ)) x
    · rfl
  · rw [hΨO i j _ (hCO i j ⟨hBr hκ, hsub i j hp⟩), p1nf4_mt_eq hN hκΛ]

end Blocks


end GWMemoir
