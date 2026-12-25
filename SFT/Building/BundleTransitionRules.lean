import SFT.Building.FormEnds

/-!
# Local rules for the transport of forms

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11.2 and 11.3; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6, the proof of
Proposition 3.39; blueprint for the stable buildings, 14.5.

The transported form `η'` is given only for the parameters `t` of a space `T` (the points of the chart), and only its values over a set `M(t) ⊆ S'` (the points with `s < R/2 + 1`) are given by the
values of `η`. The formulas for it use finitely many parameters `θ(t)`.

* `IsLocalRule`: near `y₀ ∈ S'` the values are given by a formula of `FormOperators.lean`.
* **`exists_ruleOp`**: local rules near all points give a family of operators `A(θ)`, sc-smooth for both filtrations, with `(A(θ(t)) η)(y) = η'(y)` for `y ∈ M(t)`. The operators depend on a partition of
unity of `S'`; the values over `M(t)` do not.
* `isLocalRule_zero`, `isLocalRule_transport`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open GWMemoir.Neck

noncomputable section

namespace SFT

variable {X X' : NodedSurface} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {J₀ : F →L[ℝ] F} (hJ : ∀ v, J₀ (J₀ v) = -v) {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (W : EndSystem X) (W' : EndSystem X') {T : Type*} [TopologicalSpace T]

/-- **A local rule near `y₀`**, for the relation `K(t, η, η')` between the forms on `S` and on `S'` and for the points of `M(t)`. -/
def IsLocalRule (θ : T → P) (M : T → Set X'.S) (K : T → (X.S → E2 →L[ℝ] F) → (X'.S → E2 →L[ℝ] F) → Prop) (t₀ : T) (y₀ : X'.S) : Prop :=
  ∃ (Λ : P → (X.S → E2 →L[ℝ] F) →ₗ[ℝ] X'.S → E2 →L[ℝ] F) (U : Set X'.S), y₀ ∈ U ∧ IsTransferOn hJ δ h0 hmono W W' Λ (θ t₀) U ∧
    ∀ᶠ t in 𝓝 t₀, ∀ η η', K t η η' → ∀ y ∈ U, y ∈ M t → Λ (θ t) η y = η' y

variable {δ h0 hmono W W'} {θ : T → P} {M : T → Set X'.S} {K : T → (X.S → E2 →L[ℝ] F) → (X'.S → E2 →L[ℝ] F) → Prop} {t₀ : T} {y₀ : X'.S}

/-- A rule on a neighbourhood of `(t₀, y₀)`. -/
theorem isLocalRule_of {Λ : P → (X.S → E2 →L[ℝ] F) →ₗ[ℝ] X'.S → E2 →L[ℝ] F} {U : Set X'.S} (hy : y₀ ∈ U) (hΛ : IsTransferOn hJ δ h0 hmono W W' Λ (θ t₀) U)
    (h : ∀ᶠ z in 𝓝 (t₀, y₀), ∀ η η', K z.1 η η' → z.2 ∈ M z.1 → Λ (θ z.1) η z.2 = η' z.2) : IsLocalRule hJ δ h0 hmono W W' θ M K t₀ y₀ := by
  obtain ⟨A, hA, V, hV, hAV⟩ := mem_nhds_prod_iff.1 h
  obtain ⟨V', h1, h2, h3⟩ := _root_.mem_nhds_iff.1 hV
  refine ⟨Λ, U ∩ V', ⟨hy, h3⟩, hΛ.mono hJ (hΛ.isOpen.inter h2) inter_subset_left, ?_⟩
  filter_upwards [hA] with t ht η η' hK y hyU hyM
  exact hAV (mk_mem_prod ht (h1 hyU.2)) η η' hK hyM

/-- **The rule `0`** near a point without points of `M(t)` in a neighbourhood. -/
theorem isLocalRule_zero (h : ∀ᶠ z in 𝓝 (t₀, y₀), z.2 ∉ M z.1) : IsLocalRule hJ δ h0 hmono W W' θ M K t₀ y₀ :=
  isLocalRule_of hJ (mem_univ _) (isTransferOn_zero hJ _ isOpen_univ) (h.mono fun _ hz _ _ _ h1 => absurd h1 hz)

/-- **The rule given by a smooth family of local diffeomorphisms.** -/
theorem isLocalRule_transport {G : P × X'.S → X.S} {R : P × X'.S → E2 →L[ℝ] E2} (hT : IsTransport W G R (fun _ => 1) (θ t₀) y₀) (hyW : y₀ ∉ W'.pts)
    (hK : ∀ t η η', K t η η' → ∀ y v, η' y (X'.j.J y v) = -J₀ (η' y v))
    (h : ∀ᶠ z in 𝓝 (t₀, y₀), ∀ η η', K z.1 η η' → z.2 ∈ M z.1 → ∀ v, η' z.2 v = η (G (θ z.1, z.2)) (R (θ z.1, z.2) v)) : IsLocalRule hJ δ h0 hmono W W' θ M K t₀ y₀ := by
  obtain ⟨ψ, hψ⟩ := X'.exists_isHolChart y₀
  obtain ⟨U, h1, h2⟩ := hT.exists_isTransferOn (δ := δ) (h0 := h0) (hmono := hmono) (W' := W') hJ hψ hψ.1 hyW
  refine isLocalRule_of hJ h1 h2 ?_
  filter_upwards [h, (continuousAt_snd (p := (t₀, y₀))).eventually (ψ.open_source.mem_nhds hψ.1)] with z hz hz2 η η' hk hM
  exact transportForm_eq hψ hz2 (hK _ _ _ hk _) fun v => by rw [one_smul]; exact hz η η' hk hM v

/-- **The operators given by local rules.** -/
theorem exists_ruleOp (hθ : ContinuousAt θ t₀) (h : ∀ y₀, IsLocalRule hJ δ h0 hmono W W' θ M K t₀ y₀) :
    ∃ (N : Set P) (A : P → (W.cform hJ 2 le_rfl) 0 →L[ℝ] (W'.cform hJ 2 le_rfl) 0), IsOpen N ∧ θ t₀ ∈ N ∧ ScFibMap (E := ScBanach.const P) (F := W.cform hJ 2 le_rfl) (F' := W'.cform hJ 2 le_rfl) N A ∧
      ∀ᶠ t in 𝓝 t₀, ∀ v η', K t (evLin hJ W 2 le_rfl 0 v) η' → ∀ y ∈ M t, evLin hJ W' 2 le_rfl 0 (A (θ t) v) y = η' y := by
  choose Λ U hy hΛ hv using h
  obtain ⟨ι, _, a, χ, hχ⟩ := exists_patch W' (fun y => (hΛ y).isOpen) hy
  obtain ⟨N₀, A, a1, a2, a3, a4⟩ := exists_transfer_level hJ le_rfl (Nat.le_succ 2) hχ fun i => (hΛ (a i)).zero
  obtain ⟨N₁, B, b1, b2, b3, b4⟩ := exists_transfer_level hJ (Nat.le_succ 2) le_rfl hχ.raise fun i => (hΛ (a i)).one
  obtain ⟨S₁, hS₁⟩ := exists_toRaise hJ W (le_refl 2)
  obtain ⟨S, hS⟩ := exists_ofRaise hJ W' (le_refl 2)
  have hN := a1.inter b1
  have hd : ∀ G : ScBanach, IsScDomain ((ScBanach.const P).prod G) ((N₀ ∩ N₁) ×ˢ (univ : Set (G 0))) := fun G => isScDomain_open (X := (ScBanach.const P).prod G) (hN.prod isOpen_univ)
  refine ⟨N₀ ∩ N₁, A, hN, ⟨a2, b2⟩, ⟨IsScSmooth.of_subset (hd _) (prod_mono_left inter_subset_left) a3, fun p => S 0 (B p.1 (S₁ 0 p.2)), ?_, fun t ht v => ?_⟩, ?_⟩
  · have h1 : IsScSmooth (E := (ScBanach.const P).prod (W.cform hJ 2 le_rfl).shift) (F := (ScBanach.const P).prod (W.raise.cform hJ 3 (Nat.le_succ 2))) ((N₀ ∩ N₁) ×ˢ univ) fun p => (p.1, S₁ 0 p.2) :=
      IsScSmooth.scPair (hd _) (((ScBanach.const P).prodFstOp _).isScSmooth (hd _)) ((S₁.comp ((ScBanach.const P).prodSndOp _)).isScSmooth (hd _))
    have h2 := IsScSmooth.comp (hd _) (isScDomain_open (X := (ScBanach.const P).prod (W.raise.cform hJ 3 (Nat.le_succ 2))) (b1.prod isOpen_univ)) b3 h1 fun p hp => ⟨hp.1.2, mem_univ _⟩
    exact IsScSmooth.comp (hd _) (isScDomain_univ _) (S.isScSmooth (isScDomain_univ _)) h2 (mapsTo_univ _ _)
  · refine evLin_injective hJ W' 2 le_rfl 0 ?_
    rw [a4 t ht.1]
    have h1 : evLin hJ W' 2 le_rfl 0 ((W'.cform hJ 2 le_rfl).toBase 1 (S 0 (B t (S₁ 0 v)))) = evLin hJ W'.raise 3 (Nat.le_succ 2) 0 (B t (S₁ 0 v)) := funext fun y =>
      (EndSystem.EndBundle.ev_base _ _ _).trans (hS 0 _ y)
    have h2 : evLin hJ W 2 le_rfl 0 ((W.cform hJ 2 le_rfl).toBase 1 v) = evLin hJ W.raise 3 (Nat.le_succ 2) 0 (S₁ 0 v) := funext fun y =>
      (EndSystem.EndBundle.ev_base _ _ _).trans (hS₁ 0 v y).symm
    rw [h1, b4 t ht.2, h2]
  · filter_upwards [hθ.eventually (hN.mem_nhds ⟨a2, b2⟩), eventually_all.2 fun i => hv (a i)] with t ht hvt v η' hk y hyM
    rw [a4 (θ t) ht.1]
    have h1 : ∀ i, χ i y • Λ (a i) (θ t) (evLin hJ W 2 le_rfl 0 v) y = χ i y • η' y := fun i => by
      by_cases h2 : y ∈ tsupport (χ i)
      · rw [hvt i _ _ hk y (hχ.sub i h2) hyM]
      · rw [image_eq_zero_of_notMem_tsupport h2, zero_smul, zero_smul]
    exact (Finset.sum_congr rfl fun i _ => h1 i).trans (by rw [← Finset.sum_smul, hχ.sum, one_smul])

end SFT
