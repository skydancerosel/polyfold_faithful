import SFT.Building.FilledNecksIface

/-!
# The filled section on all necks

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.4; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §4.4.

* `VP X j`: the parameters of the neck `j`: `(r_m, c^x, c^y)` at an interface pair, `a` at a node; `evN`: the parameters of all necks as functions of `(r, (c^x, c^y), a)`. The parameter `r_m` of an interface is the same for all its pairs.
* **`exists_neckEstimates`**: the necks of a building, with matched trivializations and gluing families, such that the filled section has on every level the estimates `NeckEstimateOver` on all necks, for all large `σ`. This is the condition on the
  necks in `NeckSystem.exists_constFamilyOver`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General GWMemoir.Neck Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm hiding fillLvl
open SFT.Orbit hiding Tgt

local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Filler

open SFT BuildingData BuildingDisks NodedSurface EndSystem EndBundle ChartData SecCoord

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

/-! ## 1. The parameters of the necks -/

/-- **The parameters of the neck `j`**. -/
def VP (X : ChartData δ) : Pr X.B → Type
  | .inl _ => ℝ × ℝ × ℝ
  | .inr _ => ℂ

instance (X : ChartData δ) : ∀ j, NormedAddCommGroup (VP X j)
  | .inl _ => inferInstanceAs (NormedAddCommGroup (ℝ × ℝ × ℝ))
  | .inr _ => inferInstanceAs (NormedAddCommGroup ℂ)

instance (X : ChartData δ) : ∀ j, NormedSpace ℝ (VP X j)
  | .inl _ => inferInstanceAs (NormedSpace ℝ (ℝ × ℝ × ℝ))
  | .inr _ => inferInstanceAs (NormedSpace ℝ ℂ)

instance (X : ChartData δ) : ∀ j, FiniteDimensional ℝ (VP X j)
  | .inl _ => inferInstanceAs (FiniteDimensional ℝ (ℝ × ℝ × ℝ))
  | .inr _ => inferInstanceAs (FiniteDimensional ℝ ℂ)

/-- The parameters of the neck `j`: `(r_m, c^x_z, c^y_z)` or `a_e`. -/
def evN₁ (X : ChartData δ) : ∀ j, PV X →L[ℝ] VP X j
  | .inl z => ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin X.B.top => ℝ) (ifaceIdx X.hB z)).comp (ContinuousLinearMap.fst ℝ _ _)).prod
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : IfacePair X.B => ℝ × ℝ) z).comp ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ (Fin X.B.top → ℝ) _)))
  | .inr e => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : FloorNode X.B => ℂ) e).comp ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ (Fin X.B.top → ℝ) _))

/-- **The parameters of all necks.** -/
def evN (X : ChartData δ) : PV X →L[ℝ] ∀ j, VP X j := ContinuousLinearMap.pi (evN₁ X)

/-- The domain of the parameters of the neck `j`: `{r ≥ 0}` at an interface pair. -/
def cP (X : ChartData δ) : ∀ j, Set (VP X j)
  | .inl _ => {b : ℝ × ℝ × ℝ | 0 ≤ b.1}
  | .inr _ => (univ : Set ℂ)

lemma evN_mem (X : ChartData δ) : ∀ b ∈ pvQ X, evN X b ∈ univ.pi (cP X) := fun b hb j _ => by
  cases j with
  | inl z => exact hb _
  | inr e => exact mem_univ _

/-- The parameters which change the gluing are a partial quadrant. -/
theorem isPartialQuadrant_pvQ (X : ChartData δ) : IsPartialQuadrant (ScBanach.const (PV X)) (pvQ X) :=
  ⟨X.B.top, ScBanach.const ((IfacePair X.B → ℝ × ℝ) × (FloorNode X.B → ℂ)), { lvl := fun _ => ContinuousLinearEquiv.refl ℝ (PV X), incl_comm := fun _ _ => rfl }, rfl⟩

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} (C : SecCoord X 𝒜 h)

/-- The same values near the ends, on the level `0`. -/
lemma NearAt.toBase' {ι : Type} [Fintype ι] {ℓ m : ℕ} {d : ℕ → ℝ} {h0 : 0 ≤ d 0} {hmono : StrictMono d} (hℓ : 2 ≤ ℓ) {S : ℝ} (hS : 0 ≤ S) {x x' : (pairSc ℓ d h0 hmono (Option ι)) m} (h : NearAt S x x') :
    NearAt S ((pairSc ℓ d h0 hmono (Option ι)).toBase m x) ((pairSc ℓ d h0 hmono (Option ι)).toBase m x') := by
  obtain ⟨f, hf⟩ := exists_isRep_one (show 2 ≤ ℓ + m by omega) x
  obtain ⟨f', hf'⟩ := exists_isRep_one (show 2 ≤ ℓ + m by omega) x'
  exact nearAt_of_rep (hk := (by omega : 2 ≤ ℓ + 0)) hS (isRep_toBase hℓ hf) (isRep_toBase hℓ hf') fun b y hy => h.eq_rep hS hf hf' b hy

/-! ## 2. One neck -/

/-- **The conclusion for one neck `j`**, for all choices on the other necks. -/
def NeckData₁ (f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0) (j : Pr X.B) (𝒯j : NeckTriv (mapBundle 𝒜 h.free) (mapTerm 𝒜 X.B.a X.B.u) (pairEnds X j) (Fin (finrank ℝ E)))
    (Lj : VP X j → ScOperator (pairSc 3 (wtP X j) (wtP_pos X j).le (wtP_mono X j) (Option (Fin (finrank ℝ E)))) (pairSc 2 (wtP X j) (wtP_pos X j).le (wtP_mono X j) (Option (Fin (finrank ℝ E))))) (k₀ : ∀ m, (pS X j) m) : Prop :=
  ∀ (𝒯 : ∀ j : Pr X.B, NeckTriv (mapBundle 𝒜 h.free) (mapTerm 𝒜 X.B.a X.B.u) (pairEnds X j) (Fin (finrank ℝ E)))
    (L : ∀ j, VP X j → ScOperator (pairSc 3 (wtP X j) (wtP_pos X j).le (wtP_mono X j) (Option (Fin (finrank ℝ E)))) (pairSc 2 (wtP X j) (wtP_pos X j).le (wtP_mono X j) (Option (Fin (finrank ℝ E))))),
    𝒯 j = 𝒯j → L j = Lj → (∀ i, Matched C i (𝒯 i)) →
    ∀ (M : ∀ i, NeckMaps (mapBundle 𝒜 h).isMatched_free ((pairSystem (h := h) 𝒯).𝒯 i) (ℓ := 2) le_rfl ((pairSystem (h := h) 𝒯).h0 i) ((pairSystem (h := h) 𝒯).hmono i)) (χ : Pr X.B → ℝ → ℝ)
      (_ : ∀ i, IsNeckProfile ((pairSystem (h := h) 𝒯).𝒯 i).s₀ (χ i)) (_ : ∃ R, ∀ s ≤ -R, χ j s = 1) (x₀ : ∀ m, secF 𝒜 h m) (_ : ∃ S₁ : ℝ, ∀ m, NearAt S₁ ((pS X j).toBase m (rhoN M j m (x₀ m))) ((pS X j).toBase m (k₀ m)))
      (Φ : ScOperator (SecSp 𝒜 h) (kerSp X 𝒜 h)) (_ : ∀ k, Φ 0 (kerIncl X 𝒜 h 0 k) = k) (_ : ∀ ξ, SecSp.par (kerIncl X 𝒜 h 0 (Φ 0 ξ)) = SecSp.par ξ)
      (_ : ∀ ξ (i : Pr X.B) b (p : ℝ × ℝ), 2 ≤ p.1 → SecSp.val (kerIncl X 𝒜 h 0 (Φ 0 ξ)) (polP X i b p) = SecSp.val ξ (polP X i b p)),
      ∃ σ₀ : ℝ, ∀ σ, σ₀ ≤ σ → ∀ m, (pairSystem (h := h) 𝒯).NeckEstimateOver M (cP X) L (evN_mem X) (pv₀ X) σ m j (filN M χ x₀ Φ f m)

theorem exists_neckData₁ (hB : ∀ m, X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) {Fc : FibreChange C} {D : X.CRData} {f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} {W : Set ((KSrc X 𝒜 h) 0)} {s₂ : ℝ} (hf : IsReadSection Fc D f W s₂) (j : Pr X.B) :
    ∃ (𝒯j : NeckTriv (mapBundle 𝒜 h.free) (mapTerm 𝒜 X.B.a X.B.u) (pairEnds X j) (Fin (finrank ℝ E)))
      (Lj : VP X j → ScOperator (pairSc 3 (wtP X j) (wtP_pos X j).le (wtP_mono X j) (Option (Fin (finrank ℝ E)))) (pairSc 2 (wtP X j) (wtP_pos X j).le (wtP_mono X j) (Option (Fin (finrank ℝ E))))) (h₀ : (pS X j) 0) (k₀ : ∀ m, (pS X j) m),
      GluingFamily 𝒯j (cP X j) Lj ∧ Matched C j 𝒯j ∧ (∀ m, (pS X j).toBase m (k₀ m) = h₀) ∧ NeckData₁ C f j 𝒯j Lj k₀ := by
  cases j with
  | inl z =>
    obtain ⟨P, γ, c, A, hA, h1, h2, h3, h4, h5, hread⟩ := hf.iface z
    obtain ⟨𝒯j, h₀, hh, hG, hM, S, hS, hn⟩ := exists_ifaceTriv C hB z hA h1 h2 h3 h4 h5
    refine ⟨𝒯j, _, h₀, fun m => (hh m).choose, hG, hM, fun m => (hh m).choose_spec, ?_⟩
    intro 𝒯 L e1 e2 hMa M χ hχ hR x₀ hx₀ Φ hΦ hp hv
    obtain ⟨S₁, hx₀⟩ := hx₀
    obtain ⟨R, hR⟩ := hR
    refine neckEstimate_iface C M hχ x₀ hf hΦ hp hv hMa z hA hread (e1 ▸ e2 ▸ hG) (α := fun a => a) (fun _ => rfl) (k₀ := fun m => (hh m).choose) (e2 ▸ ?_) (S₁ := max S S₁) (fun m => ?_) fun m => (hx₀ m).mono' (le_max_right _ _)
    · exact IsNeckSection.orbit P.2 h2 c hA h5 _ hh (hχ (.inl z)).prof hR
    · exact (NearAt.of_eq (hh m).choose_spec).trans' (hn.mono' (le_max_left _ _))
  | inr e =>
    obtain ⟨A, hA, hc, hA0, hread⟩ := hf.node e
    have hg4 : ∀ p ∈ ball (0 : ℂ) (1 / 4), ‖p‖ < 1 / 4 := fun p hp => mem_ball_zero_iff.1 hp
    obtain ⟨𝒯j, h₀, hh, hG, hM, S, hS, hn⟩ := exists_nodeTriv C hB e hA hc hA0 hg4
    refine ⟨𝒯j, _, h₀, fun m => (hh m).choose, hG, hM, fun m => (hh m).choose_spec, ?_⟩
    intro 𝒯 L e1 e2 hMa M χ hχ hR x₀ hx₀ Φ hΦ hp hv
    refine neckEstimate_node C M hχ x₀ hf hΦ hv hMa e hA hread (e1 ▸ e2 ▸ hG) (α := fun a => a) (fun _ => rfl) (k₀ := fun m => (hh m).choose) (e2 ▸ ?_) (S₁ := S) fun m => ?_
    · have hK : X.B.u (nodeL e) ∈ C.Λ.K (.inr e) := C.Λ.sub (.inr e, false) ((C.Λ.near (.inr e, false)).self_of_nhds (nodeL_notMem e))
      have e0 : C.κ (nodeL e) = C.Λ.ch (.inr e) := C.Λ.ch_eq (.inr e, false)
      exact IsNeckSection.node hA (e0 ▸ C.Λ.diffeo (.inr e)) (by rw [e0]; exact C.Λ.source _ hK) (hc.mono fun q hq => hq 0) hg4 hh
    · exact (NearAt.of_eq (hh m).choose_spec).trans' hn

/-! ## 3. All necks -/

/-- **The estimates on all necks.** Let `f` be the filled section near a building over a closed target, read on the necks as the filled operators. There are trivializations `𝒯_j` of the necks, matched with the readings, and the gluing
families `L_j` of the linearized filled operators, such that for all restriction and extension maps `M` and every projection `Φ` onto the space of the good coordinates which keeps the parameters and the values near the ends (`exists_neckProj`),
there are shear profiles `χ` and a section `x₀` in all levels for which the filled section in the variables `(b, (c, x))` has the estimates `NeckEstimateOver` on every level, on all necks, for all large `σ`. -/
theorem exists_neckEstimates (hB : ∀ m, X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) {Fc : FibreChange C} {D : X.CRData} {f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} {W : Set ((KSrc X 𝒜 h) 0)} {s₂ : ℝ} (hf : IsReadSection Fc D f W s₂) :
    ∃ (𝒯 : ∀ j : Pr X.B, NeckTriv (mapBundle 𝒜 h.free) (mapTerm 𝒜 X.B.a X.B.u) (pairEnds X j) (Fin (finrank ℝ E)))
      (L : ∀ j, VP X j → ScOperator (pairSc 3 (wtP X j) (wtP_pos X j).le (wtP_mono X j) (Option (Fin (finrank ℝ E)))) (pairSc 2 (wtP X j) (wtP_pos X j).le (wtP_mono X j) (Option (Fin (finrank ℝ E))))),
      (∀ j, GluingFamily (𝒯 j) (cP X j) (L j)) ∧ (∀ j, Matched C j (𝒯 j)) ∧
      ∀ (M : ∀ i, NeckMaps (mapBundle 𝒜 h).isMatched_free ((pairSystem (h := h) 𝒯).𝒯 i) (ℓ := 2) le_rfl ((pairSystem (h := h) 𝒯).h0 i) ((pairSystem (h := h) 𝒯).hmono i))
        (Φ : ScOperator (SecSp 𝒜 h) (kerSp X 𝒜 h)), (∀ k, Φ 0 (kerIncl X 𝒜 h 0 k) = k) → (∀ ξ, SecSp.par (kerIncl X 𝒜 h 0 (Φ 0 ξ)) = SecSp.par ξ) →
        (∀ ξ (i : Pr X.B) b (p : ℝ × ℝ), 2 ≤ p.1 → SecSp.val (kerIncl X 𝒜 h 0 (Φ 0 ξ)) (polP X i b p) = SecSp.val ξ (polP X i b p)) →
        ∃ (χ : Pr X.B → ℝ → ℝ) (_ : ∀ i, IsNeckProfile ((pairSystem (h := h) 𝒯).𝒯 i).s₀ (χ i)) (x₀ : ∀ m, secF 𝒜 h m) (_ : ∀ m, (sec (mapBundle 𝒜 h).isMatched_free 3 (Nat.le_succ 2)).toBase m (x₀ m) = x₀ 0),
          ∃ σ₀ : ℝ, ∀ σ, σ₀ ≤ σ → ∀ m j, (pairSystem (h := h) 𝒯).NeckEstimateOver M (cP X) L (evN_mem X) (pv₀ X) σ m j (filN M χ x₀ Φ f m) := by
  choose 𝒯 L h₀ k₀ hG hM hk hest using exists_neckData₁ C hB hf
  refine ⟨𝒯, L, hG, hM, fun M Φ hΦ hp hv => ?_⟩
  let χ : Pr X.B → ℝ → ℝ := fun j s => X.β (s - -((𝒯 j).s₀ + 3))
  have hχ : ∀ i, IsNeckProfile ((pairSystem (h := h) 𝒯).𝒯 i).s₀ (χ i) := fun i => (isNeckProfile_cutoff X.hβ (𝒯 i).s₀).1
  obtain ⟨x₀, hx, hx₀⟩ := exists_endSec M hk
  choose σ₀ hσ₀ using fun j => hest j 𝒯 L rfl rfl hM M χ hχ ⟨_, (isNeckProfile_cutoff X.hβ (𝒯 j).s₀).2⟩ x₀ ⟨_, fun m => (hx₀ j m).toBase' (by norm_num) (by linarith [(𝒯 j).one_le])⟩ Φ hΦ hp hv
  obtain ⟨σ₁, hσ₁⟩ := Finite.exists_le σ₀
  exact ⟨χ, hχ, x₀, hx, σ₁, fun σ hσ m j => hσ₀ j σ ((hσ₁ j).trans hσ) m⟩

end SFT.Filler
