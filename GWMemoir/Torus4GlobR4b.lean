import GWMemoir.Torus4GlobR4a
import GWMemoir.Reparam255

/-!
# Families of transitions through a smooth family of diffeomorphisms

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6 (Theorem 2.55, p. 56)
and §3.1 (p. 66), for the relabelling `14 | 23` of `GWMemoir.Torus4GlobS2`.

Let `Nf : ℂ × S → S` be smooth at the points of `Λ × S`, `Λ ⊆ ℂ` open.  In the disc charts the
transitions through `N_κ = Nf(κ, ·)` (`mtrans` of `GWMemoir.Torus4GlobR1`) form a jointly smooth
family `(κ, p) ↦ stripPt_{z'} (Nf (κ, discPt_z p))` (`t4r4_mt`, `t4r4_contDiffOn_mt`).

Near `κ₀ ∈ Λ` the compact sets of the pieces can be taken uniform in `κ`:

* `t4r4_tube`: there is `r > 0` with `B̄(κ₀, r) ⊆ Λ` such that, for `κ, κ' ∈ B̄(κ₀, r)`, a point of
  the closed disc sent by `N_{κ'}` into `T_j` is sent by `N_κ` into the open disc `D_j ⊇ T_j`;
* `t4r4_K`: the points of the closed disc sent into `T` by some `N_{κ'}`, `κ' ∈ B̄(κ₀, r)`; it is
  compact (`t4r4_isCompact_K`);
* `t4r4_exists_Ψ`: a jointly smooth `Ψ` which agrees with the transitions near `B̄(κ₀, r) × K`;
* **`t4r4_cond`**: `Ψ(κ, ·)` is a change of disc charts on `K` (`rp255_Cond`) for `κ ∈ B̄(κ₀, r)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open GWMemoir.Reparam255

noncomputable section

namespace GWMemoir

/-! ## 1. The joint transitions -/

section Joint

variable {m : ℕ} {X : NodalSurface m} (hT : ChartsOnto X)
variable {Λ : Set ℂ} {Nf : ℂ × X.S → X.S}

variable (Nf) in
/-- `(κ, p) ↦ Nf (κ, discPt_z p)`. -/
def t4r4_jm (z : X.S) (ε : ℝ) (q : ℂ × (ℝ × ℝ)) : X.S := Nf (q.1, X.discPt z ε q.2)

variable (Nf) in
/-- **The joint transition** `(κ, p) ↦ stripPt_{z'} (Nf (κ, discPt_z p))`. -/
def t4r4_mt (z : X.S) (ε : ℝ) (z' : X.S) (ε' : ℝ) (q : ℂ × (ℝ × ℝ)) : ℝ × ℝ :=
  stripPt z' ε' (t4r4_jm Nf z ε q)

variable (Λ Nf) in
/-- Its domain. -/
def t4r4_U (z : X.S) (ε : ℝ) (z' : X.S) : Set (ℂ × (ℝ × ℝ)) :=
  (Λ ×ˢ univ) ∩ t4r4_jm Nf z ε ⁻¹' (extChartAt 𝓘(ℝ, E2) z').source

variable (Λ Nf) in
/-- The points sent into the disc of `(z', ε')`. -/
def t4r4_U' (z : X.S) (ε : ℝ) (z' : X.S) (ε' : ℝ) : Set (ℂ × (ℝ × ℝ)) :=
  (Λ ×ˢ univ) ∩ t4r4_jm Nf z ε ⁻¹' discSet z' ε'

variable (hNf : ∀ κ ∈ Λ, ∀ y, ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ Nf (κ, y))

include hT hNf in
lemma t4r4_jm_contMDiffAt (z : X.S) (ε : ℝ) {q : ℂ × (ℝ × ℝ)} (hq : q.1 ∈ Λ) :
    ContMDiffAt 𝓘(ℝ, ℂ × (ℝ × ℝ)) 𝓘(ℝ, E2) ∞ (t4r4_jm Nf z ε) q := by
  have h1 : ContMDiffAt 𝓘(ℝ, ℂ × (ℝ × ℝ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) ∞
      (fun q : ℂ × (ℝ × ℝ) => (q.1, X.discPt z ε q.2)) q :=
    (contDiff_fst.contMDiff.contMDiffAt).prodMk
      ((contMDiff_discPt hT z ε).contMDiffAt.comp q contDiff_snd.contMDiff.contMDiffAt)
  exact (hNf q.1 hq _).comp q h1

include hT hNf in
lemma t4r4_jm_continuousOn (z : X.S) (ε : ℝ) {s : Set (ℂ × (ℝ × ℝ))} (hs : ∀ q ∈ s, q.1 ∈ Λ) :
    ContinuousOn (t4r4_jm Nf z ε) s := fun q hq =>
  (t4r4_jm_contMDiffAt hT hNf z ε (hs q hq)).continuousAt.continuousWithinAt

variable (hΛ : IsOpen Λ)

include hT hNf hΛ in
lemma t4r4_isOpen_U (z : X.S) (ε : ℝ) (z' : X.S) : IsOpen (t4r4_U Λ Nf z ε z') :=
  (t4r4_jm_continuousOn hT hNf z ε fun _ hq => hq.1).isOpen_inter_preimage
    (hΛ.prod isOpen_univ) (isOpen_extChartAt_source z')

include hT hNf hΛ in
lemma t4r4_isOpen_U' (z : X.S) (ε : ℝ) (z' : X.S) (ε' : ℝ) : IsOpen (t4r4_U' Λ Nf z ε z' ε') :=
  (t4r4_jm_continuousOn hT hNf z ε fun _ hq => hq.1).isOpen_inter_preimage
    (hΛ.prod isOpen_univ) (isOpen_discSet z' ε')

lemma t4r4_U'_sub (z : X.S) (ε : ℝ) (z' : X.S) (ε' : ℝ) :
    t4r4_U' Λ Nf z ε z' ε' ⊆ t4r4_U Λ Nf z ε z' := fun _ hq => ⟨hq.1, hq.2.1⟩

include hT hNf in
lemma t4r4_contDiffOn_mt (z : X.S) (ε : ℝ) (z' : X.S) (ε' : ℝ) :
    ContDiffOn ℝ ∞ (t4r4_mt Nf z ε z' ε') (t4r4_U Λ Nf z ε z') := by
  have h2 : ContMDiffOn 𝓘(ℝ, ℂ × (ℝ × ℝ)) 𝓘(ℝ, E2) ∞
      (fun q => extChartAt 𝓘(ℝ, E2) z' (t4r4_jm Nf z ε q)) (t4r4_U Λ Nf z ε z') :=
    (contMDiffOn_extChartAt (x := z')).comp
      (fun q hq => (t4r4_jm_contMDiffAt hT hNf z ε hq.1.1).contMDiffWithinAt)
      fun q hq => by rw [← extChartAt_source 𝓘(ℝ, E2)]; exact hq.2
  exact (contDiff_placeInv z' ε').comp_contDiffOn (contMDiffOn_iff_contDiffOn.1 h2)

lemma t4r4_mt_mem_discD {z : X.S} {ε : ℝ} {z' : X.S} {ε' : ℝ} {q : ℂ × (ℝ × ℝ)}
    (hq : q ∈ t4r4_U' Λ Nf z ε z' ε') : t4r4_mt Nf z ε z' ε' q ∈ discD :=
  hq.2.2

end Joint

/-! ## 2. Uniform compact sets -/

section Tube

variable {m : ℕ} {X : NodalSurface m} (hT : ChartsOnto X)
variable {Λ : Set ℂ} (hΛ : IsOpen Λ) {Nf : ℂ × X.S → X.S}
  (hNf : ∀ κ ∈ Λ, ∀ y, ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ Nf (κ, y))

include hT hΛ hNf in
/-- **The tube lemma for the pieces**: near `κ₀`, a point of the closed disc sent by `N_{κ'}`
into `T_j` is sent by every `N_κ` into the open set `D_j ⊇ T_j`. -/
theorem t4r4_tube {ι ι' : Type} [Finite ι] [Finite ι'] (c : ι → X.S) (e : ι → ℝ)
    (T D : ι' → Set X.S) (hTc : ∀ j, IsClosed (T j)) (hD : ∀ j, IsOpen (D j))
    (hTD : ∀ j, T j ⊆ D j) {κ₀ : ℂ} (hκ₀ : κ₀ ∈ Λ) :
    ∃ r > 0, Metric.closedBall κ₀ r ⊆ Λ ∧ ∀ i j, ∀ κ ∈ Metric.closedBall κ₀ r,
      ∀ κ' ∈ Metric.closedBall κ₀ r, ∀ p ∈ closedDisc,
        t4r4_jm Nf (c i) (e i) (κ', p) ∈ T j → t4r4_jm Nf (c i) (e i) (κ, p) ∈ D j := by
  have hev : ∀ i j, ∀ p ∈ closedDisc, ∀ᶠ w : (ℂ × ℂ) × (ℝ × ℝ) in 𝓝 ((κ₀, κ₀), p),
      (t4r4_jm Nf (c i) (e i) (w.1.2, w.2) ∈ T j →
        t4r4_jm Nf (c i) (e i) (w.1.1, w.2) ∈ D j) := by
    intro i j p _
    have hjm : ContinuousAt (t4r4_jm Nf (c i) (e i)) (κ₀, p) :=
      (t4r4_jm_contMDiffAt hT hNf (c i) (e i) (q := (κ₀, p)) hκ₀).continuousAt
    have hc1 : ContinuousAt (fun w : (ℂ × ℂ) × (ℝ × ℝ) => t4r4_jm Nf (c i) (e i) (w.1.1, w.2))
        ((κ₀, κ₀), p) :=
      ContinuousAt.comp (x := ((κ₀, κ₀), p))
        (f := fun w : (ℂ × ℂ) × (ℝ × ℝ) => (w.1.1, w.2)) hjm
        ((continuous_fst.comp continuous_fst).prodMk continuous_snd).continuousAt
    have hc2 : ContinuousAt (fun w : (ℂ × ℂ) × (ℝ × ℝ) => t4r4_jm Nf (c i) (e i) (w.1.2, w.2))
        ((κ₀, κ₀), p) :=
      ContinuousAt.comp (x := ((κ₀, κ₀), p))
        (f := fun w : (ℂ × ℂ) × (ℝ × ℝ) => (w.1.2, w.2)) hjm
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd).continuousAt
    by_cases h : t4r4_jm Nf (c i) (e i) (κ₀, p) ∈ T j
    · filter_upwards [hc1.preimage_mem_nhds ((hD j).mem_nhds (hTD j h))] with w hw _ using hw
    · filter_upwards [hc2.preimage_mem_nhds ((hTc j).isOpen_compl.mem_nhds h)] with w hw h'
      exact absurd h' hw
  have hall : ∀ᶠ w : ℂ × ℂ in 𝓝 (κ₀, κ₀), w.1 ∈ Λ ∧ ∀ i j, ∀ p ∈ closedDisc,
      (t4r4_jm Nf (c i) (e i) (w.2, p) ∈ T j → t4r4_jm Nf (c i) (e i) (w.1, p) ∈ D j) := by
    have h1 : ∀ᶠ w : ℂ × ℂ in 𝓝 (κ₀, κ₀), w.1 ∈ Λ :=
      continuous_fst.continuousAt.preimage_mem_nhds (hΛ.mem_nhds hκ₀)
    refine h1.and ?_
    exact eventually_all.2 fun i => eventually_all.2 fun j =>
      isCompact_closedDisc.eventually_forall_of_forall_eventually
        (P := fun (w : ℂ × ℂ) (p : ℝ × ℝ) => t4r4_jm Nf (c i) (e i) (w.2, p) ∈ T j →
          t4r4_jm Nf (c i) (e i) (w.1, p) ∈ D j) (hev i j)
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
def t4r4_K (κ₀ : ℂ) (r : ℝ) (z : X.S) (ε : ℝ) (T : Set X.S) : Set (ℝ × ℝ) :=
  Prod.snd '' ((Metric.closedBall κ₀ r ×ˢ closedDisc) ∩ t4r4_jm Nf z ε ⁻¹' T)

include hT hNf in
lemma t4r4_isCompact_K {κ₀ : ℂ} {r : ℝ} (hr : Metric.closedBall κ₀ r ⊆ Λ) (z : X.S) (ε : ℝ)
    {T : Set X.S} (hTc : IsClosed T) : IsCompact (t4r4_K Nf κ₀ r z ε T) := by
  have hc : IsCompact (Metric.closedBall κ₀ r ×ˢ closedDisc) :=
    (isCompact_closedBall κ₀ r).prod isCompact_closedDisc
  exact (hc.of_isClosed_subset ((t4r4_jm_continuousOn hT hNf z ε fun q hq =>
    hr hq.1).preimage_isClosed_of_isClosed (Metric.isClosed_closedBall.prod
      isCompact_closedDisc.isClosed) hTc) inter_subset_left).image continuous_snd

lemma t4r4_K_sub {κ₀ : ℂ} {r : ℝ} {z : X.S} {ε : ℝ} {T : Set X.S} :
    t4r4_K Nf κ₀ r z ε T ⊆ closedDisc := by
  rintro _ ⟨q, ⟨⟨_, hq⟩, _⟩, rfl⟩
  exact hq

lemma t4r4_mem_K {κ₀ : ℂ} {r : ℝ} {z : X.S} {ε : ℝ} {T : Set X.S} {κ' : ℂ}
    (hκ' : κ' ∈ Metric.closedBall κ₀ r) {p : ℝ × ℝ} (hp : p ∈ closedDisc)
    (h : t4r4_jm Nf z ε (κ', p) ∈ T) : p ∈ t4r4_K Nf κ₀ r z ε T :=
  ⟨(κ', p), ⟨⟨hκ', hp⟩, h⟩, rfl⟩

lemma t4r4_K_tube {κ₀ : ℂ} {r : ℝ} {z : X.S} {ε : ℝ} {T D : Set X.S}
    (htube : ∀ κ ∈ Metric.closedBall κ₀ r, ∀ κ' ∈ Metric.closedBall κ₀ r, ∀ p ∈ closedDisc,
      t4r4_jm Nf z ε (κ', p) ∈ T → t4r4_jm Nf z ε (κ, p) ∈ D)
    {κ : ℂ} (hκ : κ ∈ Metric.closedBall κ₀ r) {p : ℝ × ℝ} (hp : p ∈ t4r4_K Nf κ₀ r z ε T) :
    t4r4_jm Nf z ε (κ, p) ∈ D := by
  obtain ⟨⟨κ', p⟩, ⟨⟨hκ', hp'⟩, h⟩, rfl⟩ := hp
  exact htube κ hκ κ' hκ' p hp' h

end Tube

/-! ## 3. The smooth extension of the transitions -/

section Ext

lemma t4r4_contDiff_of_open_cover {G F : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : G → F} {V W : Set G} (hV : IsOpen V) (hW : IsOpen W) (hVW : ∀ x, x ∈ V ∨ x ∈ W)
    (hf : ContDiffOn ℝ ∞ f V) (h0 : ∀ x ∈ W, f x = 0) : ContDiff ℝ ∞ f := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  rcases hVW x with hx | hx
  · exact hf.contDiffAt (hV.mem_nhds hx)
  · refine (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
    filter_upwards [hW.mem_nhds hx] with y hy using h0 y hy

variable {m : ℕ} {X : NodalSurface m} (hT : ChartsOnto X)
variable {Λ : Set ℂ} (hΛ : IsOpen Λ) {Nf : ℂ × X.S → X.S}
  (hNf : ∀ κ ∈ Λ, ∀ y, ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ Nf (κ, y))

include hT hΛ hNf in
/-- **A jointly smooth `Ψ` which agrees with the transitions near a compact `C ⊆ U'`.** -/
theorem t4r4_exists_Ψ (z : X.S) (ε : ℝ) (z' : X.S) (ε' : ℝ) {C : Set (ℂ × (ℝ × ℝ))}
    (hC : IsCompact C) (hCU : C ⊆ t4r4_U' Λ Nf z ε z' ε') :
    ∃ Ψ : ℂ × (ℝ × ℝ) → ℝ × ℝ, ContDiff ℝ ∞ Ψ ∧ ∃ O : Set (ℂ × (ℝ × ℝ)), IsOpen O ∧ C ⊆ O ∧
      O ⊆ t4r4_U' Λ Nf z ε z' ε' ∧ ∀ q ∈ O, Ψ q = t4r4_mt Nf z ε z' ε' q := by
  set V := t4r4_U' Λ Nf z ε z' ε'
  have hVo : IsOpen V := t4r4_isOpen_U' hT hNf hΛ z ε z' ε'
  obtain ⟨χ, h0, h1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    𝓘(ℝ, ℂ × (ℝ × ℝ)) (n := ⊤) hVo.isClosed_compl hC.isClosed
    (disjoint_compl_left_iff_subset.2 hCU)
  obtain ⟨O, hOo, hVO, hO⟩ := eventually_nhdsSet_iff_exists.1 h0
  obtain ⟨O', hO'o, hKO', hO'⟩ := eventually_nhdsSet_iff_exists.1 h1
  have hχ : ContDiff ℝ ∞ (χ : ℂ × (ℝ × ℝ) → ℝ) := contMDiff_iff_contDiff.1 χ.contMDiff
  refine ⟨fun q => χ q • t4r4_mt Nf z ε z' ε' q, ?_, O' ∩ V, hO'o.inter hVo,
    fun q hq => ⟨hKO' hq, hCU hq⟩, inter_subset_right, fun q hq => by simp [hO' q hq.1]⟩
  refine t4r4_contDiff_of_open_cover hVo hOo (fun q => ?_) ?_ fun q hq => by simp [hO q hq]
  · by_cases h : q ∈ V
    · exact Or.inl h
    · exact Or.inr (hVO h)
  · exact hχ.contDiffOn.smul ((t4r4_contDiffOn_mt hT hNf z ε z' ε').mono (t4r4_U'_sub z ε z' ε'))

variable {N : ℂ → Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S X.S ∞}
  (hN : ∀ κ ∈ Λ, ∀ y, N κ y = Nf (κ, y))

include hN in
lemma t4r4_mt_eq {z : X.S} {ε : ℝ} {z' : X.S} {ε' : ℝ} {q : ℂ × (ℝ × ℝ)} (hq : q.1 ∈ Λ) :
    t4r4_mt Nf z ε z' ε' q = mtrans (N q.1) z ε z' ε' q.2 := by
  simp only [t4r4_mt, t4r4_jm, mtrans, hN q.1 hq]

include hN in
lemma t4r4_mem_mtDom {z : X.S} {ε : ℝ} {z' : X.S} {ε' : ℝ} {q : ℂ × (ℝ × ℝ)}
    (hq : q ∈ t4r4_U' Λ Nf z ε z' ε') : q.2 ∈ mtDom (N q.1) z ε z' := by
  change N q.1 (X.discPt z ε q.2) ∈ (extChartAt 𝓘(ℝ, E2) z').source
  rw [hN q.1 hq.1.1]
  exact hq.2.1

include hT hN in
/-- **`Ψ(κ, ·)` is a change of disc charts on `K`** when `{κ} × K` lies in the open set where `Ψ`
agrees with the transitions through `N_κ`. -/
theorem t4r4_cond {z : X.S} {ε : ℝ} {z' : X.S} {ε' : ℝ} (hε : ε ≠ 0) (hε' : ε' ≠ 0)
    {K : Set (ℝ × ℝ)} {Ψ : ℂ × (ℝ × ℝ) → ℝ × ℝ} (hΨ : ContDiff ℝ ∞ Ψ) {O : Set (ℂ × (ℝ × ℝ))}
    (hO : IsOpen O) (hOU : O ⊆ t4r4_U' Λ Nf z ε z' ε')
    (hΨO : ∀ q ∈ O, Ψ q = t4r4_mt Nf z ε z' ε' q) {κ : ℂ} (hK : ∀ p ∈ K, (κ, p) ∈ O) :
    rp255_Cond K fun x => Ψ (κ, x) := by
  have heq : ∀ p ∈ K, Ψ (κ, p) = mtrans (N κ) z ε z' ε' p := fun p hp => by
    rw [hΨO _ (hK p hp), t4r4_mt_eq hN (hOU (hK p hp)).1.1]
  have hdom : ∀ p ∈ K, p ∈ mtDom (N κ) z ε z' := fun p hp =>
    t4r4_mem_mtDom hN (q := (κ, p)) (hOU (hK p hp))
  refine ⟨rp255_contDiff_slice hΨ κ, fun p hp p' hp' h => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · dsimp only at h
    rw [heq p hp, heq p' hp'] at h
    exact injOn_mtrans hT hε hε' (hdom p hp) (hdom p' hp') h
  · have hev : (fun x => Ψ (κ, x)) =ᶠ[𝓝 p] mtrans (N κ) z ε z' ε' := by
      have hmem : {x : ℝ × ℝ | (κ, x) ∈ O} ∈ 𝓝 p :=
        (hO.preimage (continuous_const.prodMk continuous_id)).mem_nhds (hK p hp)
      filter_upwards [hmem] with x hx
      rw [hΨO _ hx, t4r4_mt_eq hN (hOU hx).1.1]
    rw [hev.fderiv_eq]
    exact det_mtrans_ne hT hε hε' (hdom p hp)
  · change Ψ (κ, p) ∈ openStrip
    rw [hΨO _ (hK p hp)]
    exact discD_sub (t4r4_mt_mem_discD (hOU (hK p hp)))

end Ext

end GWMemoir
