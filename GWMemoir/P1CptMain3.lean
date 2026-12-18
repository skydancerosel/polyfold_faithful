import GWMemoir.P1CptMain
import GWMemoir.P1CptMain2

/-!
# Gromov compactness for `Z̄_{0,3}(ℙ¹, [ℙ¹])` from the four families of holomorphic objects

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9) and
Remark 4.10, for `Z̄_{0,3}(ℙ¹, [ℙ¹])` in the generic setting of
`memoir_theorem_1_12_p1_of_smooth` (`GWMemoir.P1Int4`): the named input
`hcs : GromovCompactness …` is derived from `P1CptFamilies`.

## The input `P1CptFamilies`

Write `Z` for the zeros of `F = ∂̄_J` in the model, `π` for the orbit map of the model and
`ev : Z → (S²)³` for the marked values (`p1cmEv`).  `P1CptFamilies` consists of

* four families of classes of zeros, `Θ_sm` on `Conf₃`, `Θ_N` (stratum `s`, anchor `e_m`) on
  `P1cmNDom m`, `Θ_T` (anchors `(e_i, e_j)`, scale `λ`) on `P1cmTDom i j λ` and `Θ_C` (corner
  `τ_m`, anchors `(e_i, e_j)`) on `P1cmCDom i j`, each continuous on its domain in the orbit space
  of the model, each value the class of a zero whose marked values are the configuration of the
  parameter (`p1cmNTrip`, `p1cmTCfg`, `p1cmCTrip` of `GWMemoir.P1CptMain2`, the marked values of
  the chart objects of `p1ce_ev`, `p1cet_T_ev`, `p1cec_ev`);
* `uniq`: two zeros with the same marked values off the small diagonal have the same class (a
  holomorphic stable map of degree `1` with three marked points is a Möbius map on its main
  component, constant on its ghost components, and is determined up to isomorphism by the
  marked values when they are not all equal);
* `diag`: a zero with marked values `(q, q, q)` is, for every pair of anchors away from `q`,
  the object of `T_{ρ⁻¹}` at `a = 0` with `κ` in the compact region `P1cptKRegion ρ`, or a corner
  object at `a₁ = 0` with `|a₂| < r_C`, once `ρ` is small for `r_C` (the classification of the
  objects with all three marked points on ghost components, by the ghost cross-ratio `κ` and the
  two chains).

These are the facts of step 12.1 (classification of the zeros) and 12.2 (the holomorphic
families in the charts, continuous in the polyfold topology) of the plan, read on the model.

## What is formalized

* **`p1cm_local_of_families`**: from `P1CptFamilies`, every `b ∈ (S²)³` has a neighbourhood `W`
  and a compact set `K` of classes of zeros containing the classes of all zeros with marked
  values in `W`:
  - `b ∈ Conf₃`: `K = Θ_sm(B̄(b, ε))`;
  - exactly two values of `b` equal: `K = Θ_N(φ(B̄(b, ε)))`, `φ` the inversion of `N_s`
    (`p1cm_N_nbhd`, `p1cm_N_cfg`);
  - `b = (q₀, q₀, q₀)`: anchors `e_i, e_j ≠ q₀` and
    `K = Θ_T(B̄(q₀, ε) × B̄(0, 1/4) × P1cptKRegion ρ) ∪ ⋃_m Θ_C(B̄(q₀, ε) × B̄(0, 1/4)²)`, by the
    case split `p1cm_diag_cases_at`, the inversions `p1cm_T_cfg`, `p1cm_C_cfg`, the continuity
    of the corner node value at the diagonal (`p1cm_continuousAt_CQ_diag`), and `diag`.
* **`p1_gromovCompactness_of_families`**: `GromovCompactness` from `P1CptFamilies`
  (`p1cm_gromovCompactness_of_local`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass
open Polyfold.SBLocalization

noncomputable section

namespace GWMemoir

/-! ## 1. Distances in `(S²)³` -/

lemma p1cm_dist_fst_le (p b : S2 × S2 × S2) : dist p.1 b.1 ≤ dist p b := by
  rw [Prod.dist_eq]; exact le_max_left _ _

lemma p1cm_dist_snd_fst_le (p b : S2 × S2 × S2) : dist p.2.1 b.2.1 ≤ dist p b := by
  rw [Prod.dist_eq, Prod.dist_eq]; exact (le_max_left _ _).trans (le_max_right _ _)

/-- Anchors with a margin: for `e_i ≠ e_j` both different from `q₀` and
`ε = min(d(q₀, e_i), d(q₀, e_j))/2`, every `q ∈ B̄(q₀, ε)` has `(e_i, e_j, q) ∈ Conf₃`. -/
lemma p1cm_anchor_margin {i j : Fin 3} (hij : i ≠ j) {q₀ : S2} (hi : pt i ≠ q₀)
    (hj : pt j ≠ q₀) :
    0 < min (dist q₀ (pt i)) (dist q₀ (pt j)) / 2 ∧
      ∀ q ∈ closedBall q₀ (min (dist q₀ (pt i)) (dist q₀ (pt j)) / 2),
        (pt i, pt j, q) ∈ p1Conf3 := by
  have di : 0 < dist q₀ (pt i) := dist_pos.2 (Ne.symm hi)
  have dj : 0 < dist q₀ (pt j) := dist_pos.2 (Ne.symm hj)
  have hm : 0 < min (dist q₀ (pt i)) (dist q₀ (pt j)) := lt_min di dj
  refine ⟨half_pos hm, fun q hq => ⟨fun e => hij (pt_injective e), ?_, ?_⟩⟩
  · intro e
    change pt i = q at e
    rw [← e, mem_closedBall, dist_comm] at hq
    have := min_le_left (dist q₀ (pt i)) (dist q₀ (pt j))
    linarith
  · intro e
    change pt j = q at e
    rw [← e, mem_closedBall, dist_comm] at hq
    have := min_le_right (dist q₀ (pt i)) (dist q₀ (pt j))
    linarith

lemma p1cm_isCompact_closedBall_S2 (q : S2) (r : ℝ) : IsCompact (closedBall q r) :=
  isClosed_closedBall.isCompact

lemma p1cm_isCompact_closedBall_conf (b : S2 × S2 × S2) (r : ℝ) : IsCompact (closedBall b r) :=
  isClosed_closedBall.isCompact

/-! ## 2. The families -/

section GW

open GroupoidalCategory.BasicConstruction GCT.VectorBundle.StrongPolyfoldBundleConstruction

variable {k : ℕ} {δ : ℝ} {k' : ℕ} {δ' : ℝ}
variable {C : GroupoidalCategory.{1}} {U : C.UniformizerConstruction} {CS : CSPred U}
  {h310 : U.HasClassUniformizers} {H : Theorem_3_13 U CS} {hCS : CSClosed U CS}
  {hPF : PointFinite U}
  {h322 : Theorem_3_22 U (gwTransitionData H hCS hPF)}
  {h16 : Theorem_1_6_sc U (gwTransitionData H hCS hPF) h310}
  {hTF : ∀ (α : C.Obj), ∀ Ψ ∈ U.F α, ∀ y : Ψ.P.SmoothLevel, IsTangentFaithfulAt Ψ y}
  {hLF : ∀ (α : C.Obj), ∀ Ψ ∈ U.F α, IsLocallyFaithful Ψ}
  {V : (gwGCT h310 H hCS hPF h322 h16).VectorBundle}
  {Fb : V.StrongBundleUniformizerConstruction (gwPolyfoldConstruction h310 H hCS hPF h322 h16)}
  {h339 : Proposition_3_39 Fb} {L : StableMapLabel omS2 3 k δ C}
  {ιV : FibreRepresentation omS2 3 k δ L V.toBanachFunctor jStd k' δ'} {hd : DbarInDom ιV}
  {c : (ofProposition_3_39 Fb h339).BundleCoveringFamily}

variable (hTF hLF Fb h339 L ιV hd c)

/-- **The four families of holomorphic objects of `Z̄_{0,3}(ℙ¹, [ℙ¹])` in the model**, with the
classification of the zeros (the input of Gromov compactness; see the module docstring).
Classes are taken in the orbit space of the model; `Z = p1Zeros`, `ev = p1cmEv`. -/
structure P1CptFamilies where
  /-- The smooth family on `Conf₃`. -/
  Θs : S2 × S2 × S2 → (gwStructure hTF hLF Fb h339 c).A.X.OrbitSpace
  /-- The family of the ghost-bubble stratum `N_s` with anchor `e_m`, parameters `(k, q, a)`. -/
  Θn : Fin 3 → Fin 3 → S2 × S2 × ℂ → (gwStructure hTF hLF Fb h339 c).A.X.OrbitSpace
  /-- The family at `D₁₂₃` with anchors `(e_i, e_j)` and scale `λ`, parameters `(q, a, κ)`. -/
  Θt : Fin 3 → Fin 3 → ℂ → S2 × ℂ × ℂ → (gwStructure hTF hLF Fb h339 c).A.X.OrbitSpace
  /-- The family of the corner `τ_m` with anchors `(e_i, e_j)`, parameters `(q, a₁, a₂)`. -/
  Θc : Fin 3 → Fin 3 → Fin 3 → S2 × ℂ × ℂ → (gwStructure hTF hLF Fb h339 c).A.X.OrbitSpace
  cont_s : ContinuousOn Θs (p1Conf3 : Set (S2 × S2 × S2))
  cont_n : ∀ s m, ContinuousOn (Θn s m) {z | P1cmNDom m z}
  cont_t : ∀ i j l, ContinuousOn (Θt i j l) {z | P1cmTDom i j l z}
  cont_c : ∀ m i j, ContinuousOn (Θc m i j) {z | P1cmCDom i j z}
  sol_s : ∀ p ∈ (p1Conf3 : Set (S2 × S2 × S2)), ∃ x ∈ p1Zeros hTF hLF Fb h339 L ιV hd c,
    (gwStructure hTF hLF Fb h339 c).A.X.π x = Θs p ∧ p1cmEv hTF hLF Fb h339 L c x = p
  sol_n : ∀ s m z, P1cmNDom m z → ∃ x ∈ p1Zeros hTF hLF Fb h339 L ιV hd c,
    (gwStructure hTF hLF Fb h339 c).A.X.π x = Θn s m z ∧
      p1cptNP s (p1cmEv hTF hLF Fb h339 L c x) = p1cmNTrip m z
  sol_t : ∀ i j l z, P1cmTDom i j l z → ∃ x ∈ p1Zeros hTF hLF Fb h339 L ιV hd c,
    (gwStructure hTF hLF Fb h339 c).A.X.π x = Θt i j l z ∧
      p1cmEv hTF hLF Fb h339 L c x = p1cmTCfg i j l z
  sol_c : ∀ m i j z, P1cmCDom i j z → ∃ x ∈ p1Zeros hTF hLF Fb h339 L ιV hd c,
    (gwStructure hTF hLF Fb h339 c).A.X.π x = Θc m i j z ∧
      p1cptCP m (p1cmEv hTF hLF Fb h339 L c x) = p1cmCTrip i j z
  /-- Zeros with the same marked values off the small diagonal have the same class. -/
  uniq : ∀ x ∈ p1Zeros hTF hLF Fb h339 L ιV hd c, ∀ y ∈ p1Zeros hTF hLF Fb h339 L ιV hd c,
    p1cmEv hTF hLF Fb h339 L c x = p1cmEv hTF hLF Fb h339 L c y →
      ¬ P1cmDiag (p1cmEv hTF hLF Fb h339 L c x) →
      (gwStructure hTF hLF Fb h339 c).A.X.π x = (gwStructure hTF hLF Fb h339 c).A.X.π y
  /-- The zeros over the small diagonal are `T` objects at `a = 0` with `κ` in the compact region
  or corner objects at `a₁ = 0` with small `a₂`. -/
  diag : ∀ rC > (0 : ℝ), ∃ ρ₁ > (0 : ℝ), ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₁ → ∀ (i j : Fin 3) (q : S2),
    (pt i, pt j, q) ∈ p1Conf3 → ∀ x ∈ p1Zeros hTF hLF Fb h339 L ιV hd c,
      p1cmEv hTF hLF Fb h339 L c x = (q, q, q) →
      (∃ κ, P1cptKRegion ρ κ ∧
          (gwStructure hTF hLF Fb h339 c).A.X.π x = Θt i j ((ρ : ℂ))⁻¹ (q, 0, κ)) ∨
        (∃ (m : Fin 3) (a₂ : ℂ), ‖a₂‖ < rC ∧
          (gwStructure hTF hLF Fb h339 c).A.X.π x = Θc m i j (q, 0, a₂))

variable {hTF hLF Fb h339 L ιV hd c}

/-! ## 3. The local cover -/

/-- **The local cover over `(S²)³` from the families** (`p1cm_local_of_families`). -/
theorem p1cm_local_of_families (F : P1CptFamilies hTF hLF Fb h339 L ιV hd c)
    (b : S2 × S2 × S2) : ∃ W ∈ 𝓝 b,
      ∃ K : Set (gwStructure hTF hLF Fb h339 c).A.X.OrbitSpace, IsCompact K ∧
        K ⊆ (gwStructure hTF hLF Fb h339 c).A.X.π '' p1Zeros hTF hLF Fb h339 L ιV hd c ∧
        ∀ x ∈ p1Zeros hTF hLF Fb h339 L ιV hd c, p1cmEv hTF hLF Fb h339 L c x ∈ W →
          (gwStructure hTF hLF Fb h339 c).A.X.π x ∈ K := by
  by_cases hb1 : b ∈ (p1Conf3 : Set (S2 × S2 × S2))
  · -- the smooth family
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 p1Conf3.isOpen b hb1
    have hsub : closedBall b (ε / 2) ⊆ (p1Conf3 : Set (S2 × S2 × S2)) :=
      (closedBall_subset_ball (half_lt_self hε)).trans hball
    refine ⟨ball b (ε / 2), ball_mem_nhds b (half_pos hε), F.Θs '' closedBall b (ε / 2),
      (p1cm_isCompact_closedBall_conf b _).image_of_continuousOn (F.cont_s.mono hsub), ?_, ?_⟩
    · rintro _ ⟨p, hp, rfl⟩
      obtain ⟨x, hx, hπ, -⟩ := F.sol_s p (hsub hp)
      exact ⟨x, hx, hπ⟩
    · intro x hx hW
      have hp := ball_subset_closedBall hW
      obtain ⟨y, hy, hπ, hev⟩ := F.sol_s (p1cmEv hTF hLF Fb h339 L c x) (hsub hp)
      rw [F.uniq x hx y hy hev.symm (p1cm_not_diag_of_conf (hsub hp)), hπ]
      exact mem_image_of_mem _ hp
  by_cases hb2 : P1cmDiag b
  swap
  · -- the ghost-bubble families
    obtain ⟨s, m, ε, hε, HN⟩ := p1cm_N_nbhd hb1 hb2
    set φ : S2 × S2 × S2 → S2 × S2 × ℂ := fun p =>
      ((p1cptNP s p).1, p1cptNQ (pt m) (p1cptNP s p), p1cptNA (pt m) (p1cptNP s p))
    have hφc : ContinuousOn φ (closedBall b ε) := by
      refine (continuous_fst.comp (p1cm_continuous_NP s)).continuousOn.prodMk
        (ContinuousOn.prodMk ?_ ?_)
      · exact (p1cpt_N_continuousOn_Q (pt m)).comp (p1cm_continuous_NP s).continuousOn
          fun p hp => (HN p hp).1
      · exact (p1cpt_N_continuousOn_A (pt m)).comp (p1cm_continuous_NP s).continuousOn
          fun p hp => (HN p hp).1
    have hmaps : MapsTo φ (closedBall b ε) {z | P1cmNDom m z} := fun p hp =>
      (p1cm_N_cfg m (HN p hp).1).1
    refine ⟨ball b ε, ball_mem_nhds b hε, (F.Θn s m ∘ φ) '' closedBall b ε,
      (p1cm_isCompact_closedBall_conf b ε).image_of_continuousOn
        ((F.cont_n s m).comp hφc hmaps), ?_, ?_⟩
    · rintro _ ⟨p, hp, rfl⟩
      obtain ⟨x, hx, hπ, -⟩ := F.sol_n s m (φ p) (hmaps hp)
      exact ⟨x, hx, hπ⟩
    · intro x hx hW
      have hp := ball_subset_closedBall hW
      obtain ⟨y, hy, hπ, hev⟩ := F.sol_n s m (φ (p1cmEv hTF hLF Fb h339 L c x)) (hmaps hp)
      have hcfg := (p1cm_N_cfg m (HN _ hp).1).2
      have hxy : p1cmEv hTF hLF Fb h339 L c x = p1cmEv hTF hLF Fb h339 L c y :=
        p1cm_NP_injective s (hev.trans hcfg).symm
      rw [F.uniq x hx y hy hxy (HN _ hp).2, hπ]
      exact mem_image_of_mem (F.Θn s m ∘ φ) hp
  · -- the small diagonal: the families at `D₁₂₃` and at the corners
    set q₀ := b.1
    have hb : b = (q₀, q₀, q₀) := p1cm_diag_eq hb2
    obtain ⟨i, j, hij, hi, hj⟩ := p1cpt_anchor2_exists q₀
    obtain ⟨hε₁, hmar⟩ := p1cm_anchor_margin hij hi hj
    set ε₁ := min (dist q₀ (pt i)) (dist q₀ (pt j)) / 2
    have hC0 : (pt i, pt j, q₀) ∈ p1Conf3 := hmar q₀ (mem_closedBall_self hε₁.le)
    obtain ⟨ρ₁, hρ₁, HD⟩ := F.diag (1 / 4) (by norm_num)
    obtain ⟨ρ, hρ, hρρ₁, hρ2, δ₀, hδ₀, Hc⟩ :=
      p1cm_diag_cases_at (rT := 1 / 4) (rC := 1 / 4) (by norm_num) (by norm_num) hρ₁
    have hρ1 : ρ < 1 := by linarith
    have hl : ((ρ : ℂ))⁻¹ ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.2 hρ.ne')
    set sA : S2 × S2 := (pt i, pt j)
    -- the parameter sets
    set PT : Set (S2 × ℂ × ℂ) :=
      closedBall q₀ ε₁ ×ˢ (closedBall (0 : ℂ) (1 / 4) ×ˢ {κ | P1cptKRegion ρ κ})
    set PC : Set (S2 × ℂ × ℂ) :=
      closedBall q₀ ε₁ ×ˢ (closedBall (0 : ℂ) (1 / 4) ×ˢ closedBall (0 : ℂ) (1 / 4))
    have hPT : IsCompact PT :=
      (p1cm_isCompact_closedBall_S2 q₀ ε₁).prod
        ((isCompact_closedBall (0 : ℂ) (1 / 4)).prod (p1cpt_kappa_region_compact ρ))
    have hPC : IsCompact PC :=
      (p1cm_isCompact_closedBall_S2 q₀ ε₁).prod
        ((isCompact_closedBall (0 : ℂ) (1 / 4)).prod (isCompact_closedBall (0 : ℂ) (1 / 4)))
    have hquart : ∀ a : ℂ, a ∈ closedBall (0 : ℂ) (1 / 4) → ‖a‖ < 1 / 2 := fun a ha => by
      rw [mem_closedBall_zero_iff] at ha; linarith
    have hPTD : PT ⊆ {z | P1cmTDom i j ((ρ : ℂ))⁻¹ z} := fun z hz =>
      ⟨hmar _ hz.1, hquart _ hz.2.1, p1cpt_kappa_region_lam_inv hρ hρ1 hz.2.2⟩
    have hPCD : PC ⊆ {z | P1cmCDom i j z} := fun z hz =>
      ⟨hmar _ hz.1, hquart _ hz.2.1, hquart _ hz.2.2⟩
    -- the neighbourhood
    have hCQ : ∀ m : Fin 3, ContinuousAt (fun p => p1cptCQ sA (p1cptCP m p)) b ∧
        p1cptCQ sA (p1cptCP m b) = q₀ := by
      intro m
      have hb' : p1cptCP m b = (q₀, q₀, q₀) := by rw [hb, p1cm_CP_diag]
      refine ⟨ContinuousAt.comp_of_eq (p1cm_continuousAt_CQ_diag (s := sA) hC0)
        (p1cm_continuous_CP m).continuousAt hb', ?_⟩
      rw [hb']; exact p1cm_CQ_diag (s := sA) hC0
    set W : Set (S2 × S2 × S2) := {p | P1ccnPre sA δ₀ p} ∩ ball b ε₁ ∩
      ⋂ m : Fin 3, {p | dist (p1cptCQ sA (p1cptCP m p)) q₀ < ε₁}
    have hW : W ∈ 𝓝 b := by
      refine inter_mem (inter_mem ?_ (ball_mem_nhds b hε₁)) (iInter_mem.2 fun m => ?_)
      · rw [hb]; exact p1cm_pre_nhds hC0 hδ₀
      · have h := (hCQ m).1.preimage_mem_nhds (ball_mem_nhds _ hε₁)
        rw [(hCQ m).2] at h
        exact h
    refine ⟨W, hW, F.Θt i j ((ρ : ℂ))⁻¹ '' PT ∪ ⋃ m : Fin 3, F.Θc m i j '' PC, ?_, ?_, ?_⟩
    · exact (hPT.image_of_continuousOn ((F.cont_t i j _).mono hPTD)).union
        (isCompact_iUnion fun m => hPC.image_of_continuousOn ((F.cont_c m i j).mono hPCD))
    · refine union_subset ?_ (iUnion_subset fun m => ?_)
      · rintro _ ⟨z, hz, rfl⟩
        obtain ⟨x, hx, hπ, -⟩ := F.sol_t i j _ z (hPTD hz)
        exact ⟨x, hx, hπ⟩
      · rintro _ ⟨z, hz, rfl⟩
        obtain ⟨x, hx, hπ, -⟩ := F.sol_c m i j z (hPCD hz)
        exact ⟨x, hx, hπ⟩
    · intro x hx hxW
      obtain ⟨⟨hpre, hball⟩, hcq⟩ := hxW
      set p := p1cmEv hTF hLF Fb h339 L c x with hpdef
      have hdist : dist p b < ε₁ := hball
      rcases Hc sA p hpre with ⟨hT, hA, hK⟩ | ⟨m, hCov⟩ | hD
      · -- the `T` clause
        set z : S2 × ℂ × ℂ := (p.2.1, p1cptTA sA ((ρ : ℂ))⁻¹ p, p1cptTK sA p)
        have hz : z ∈ PT := by
          refine ⟨?_, ?_, hK⟩
          · rw [mem_closedBall]
            change dist p.2.1 q₀ ≤ ε₁
            have := p1cm_dist_snd_fst_le p b
            rw [hb2.1] at this
            exact this.trans hdist.le
          · rw [mem_closedBall_zero_iff]; exact hA.le
        obtain ⟨y, hy, hπ, hev⟩ := F.sol_t i j _ z (hPTD hz)
        obtain ⟨hcfg, hnd⟩ := p1cm_T_cfg (i := i) (j := j) hl hT
        rw [F.uniq x hx y hy (hev.trans hcfg).symm hnd, hπ]
        exact Or.inl (mem_image_of_mem _ hz)
      · -- a corner clause
        obtain ⟨hg, h1, h2⟩ := hCov
        set z : S2 × ℂ × ℂ := (p1cptCQ sA (p1cptCP m p), (p1cptCA sA (p1cptCP m p)).1,
          (p1cptCA sA (p1cptCP m p)).2)
        have hz : z ∈ PC := by
          refine ⟨?_, ?_, ?_⟩
          · rw [mem_closedBall]; exact (mem_iInter.1 hcq m).le
          · rw [mem_closedBall_zero_iff]; exact h1.le
          · rw [mem_closedBall_zero_iff]; exact h2.le
        obtain ⟨y, hy, hπ, hev⟩ := F.sol_c m i j z (hPCD hz)
        have hcfg := (p1cm_C_cfg (i := i) (j := j) hg).2
        have hxy : p = p1cmEv hTF hLF Fb h339 L c y := p1cm_CP_injective m (hev.trans hcfg).symm
        have hnd : ¬ P1cmDiag p := by
          intro hd
          have hne := p1cm_C_not_diag hg
          rw [p1cm_diag_eq hd, p1cm_CP_diag] at hne
          exact hne rfl
        rw [F.uniq x hx y hy hxy hnd, hπ]
        exact Or.inr (mem_iUnion.2 ⟨m, mem_image_of_mem _ hz⟩)
      · -- the small diagonal
        have hq : p.1 ∈ closedBall q₀ ε₁ := by
          rw [mem_closedBall]
          have := p1cm_dist_fst_le p b
          exact this.trans hdist.le
        have hpq : p1cmEv hTF hLF Fb h339 L c x = (p.1, p.1, p.1) := p1cm_diag_eq hD
        rcases HD ρ hρ hρρ₁ i j p.1 (hmar _ hq) x hx hpq with ⟨κ, hκ, hπ⟩ | ⟨m, a₂, ha₂, hπ⟩
        · refine Or.inl ⟨(p.1, 0, κ), ⟨hq, ?_, hκ⟩, hπ.symm⟩
          rw [mem_closedBall_zero_iff, norm_zero]; norm_num
        · refine Or.inr (mem_iUnion.2 ⟨m, (p.1, 0, a₂), ⟨hq, ?_, ?_⟩, hπ.symm⟩)
          · rw [mem_closedBall_zero_iff, norm_zero]; norm_num
          · rw [mem_closedBall_zero_iff]; exact ha₂.le

/-! ## 4. Gromov compactness -/

/-- **Gromov compactness for `Z̄_{0,3}(ℙ¹, [ℙ¹])` from the families**
(`p1_gromovCompactness_of_families`; memoir p. 9, Remark 4.10): with `P1CptFamilies`, the solution
set of `∂̄_J` is compact, i.e. the named input `hcs` of `memoir_theorem_1_12_p1_of_smooth` holds. -/
theorem p1_gromovCompactness_of_families (h : CRProps Fb h339 ιV hd c)
    (F : P1CptFamilies hTF hLF Fb h339 L ιV hd c) :
    GromovCompactness hTF hLF Fb h339 ιV hd c h :=
  p1cm_gromovCompactness_of_local h (p1cm_local_of_families F)

end GW

end GWMemoir
