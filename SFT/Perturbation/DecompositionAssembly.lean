import SFT.Perturbation.DecompositionMember

/-!
# The member of a chart is glued from the members of the pieces

Source: Eliashberg–Givental–Hofer, *Introduction to symplectic field theory*, 1.6; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8, 12 and 13.

* `PieceInput.IsMember`: the members `q_b` have the parameters and the maps of the pieces, for the depth `ℓ`.
* **`PieceInput.IsMember.mem_O`**: they belong to the domains of the families.
* `PieceInput.IsMember.val_off`, **`PieceInput.IsMember.val_end`**: the maps of the glued members, off the ends and on them, as in `Decomposition`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT.Perturbation

open SFT SmallDiskStructure BuildingDisks NodedSurface BuildingFamily ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

/-! ## 1. The discs of the free punctures of a family -/

section Fam

variable (A : CenterFam δ)

/-- The disc of a free puncture contains no other puncture. -/
theorem CenterFam.symm_notMem_punct {y : (NodedSurface.sigma A.Y).S} (hy : y ∈ A.B.neg ∪ A.B.pos) {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) (h0 : ζ ≠ 0) : (A.𝓕.𝔅.chart y).symm ζ ∉ A.B.punct := fun h => by
  have hyp := mem_punct_of_free hy
  have hh := A.𝓕.𝔅.isHolChart (Or.inl hyp)
  by_cases h1 : (A.𝓕.𝔅.chart y).symm ζ = y
  · have h2 := (A.𝓕.𝔅.chart y).right_inv (hh.2 (mem_closedBall_zero_iff.2 hζ))
    rw [h1, hh.1.2.1] at h2
    exact h0 h2.symm
  · exact Set.disjoint_left.1 (A.𝓕.𝔅.disjoint_disc (Or.inl h) (Or.inl hyp) h1) (A.𝓕.𝔅.mem_disc (Or.inl h)) ⟨ζ, mem_closedBall_zero_iff.2 hζ, rfl⟩

/-- Nothing is removed from the discs of the free punctures. -/
theorem CenterFam.symm_mem_dom {y : (NodedSurface.sigma A.Y).S} (hy : y ∈ A.B.neg ∪ A.B.pos) {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) (a : MultiPar A.Y) : (A.𝓕.𝔅.chart y).symm ζ ∈ MultiDisks.dom A.𝓕.𝔅.𝒟 a :=
  MultiDisks.mem_dom_iff_pt.2 fun c x w _ hw h => by
    have hw1 : ‖w‖ ≤ 1 := hw.trans ((a c).norm_lt x).le
    have h1 := A.𝓕.𝔅.free_nodal y hy c x
    rw [← chart_free hy] at h1
    exact Set.disjoint_left.1 h1 ⟨ζ, mem_closedBall_zero_iff.2 hζ, rfl⟩ ⟨_, SmallDiskStructure.pt_mem_cdisk hw1 hw1, h.symm⟩

variable {A}

/-- The value of the glued map of a member. -/
theorem CenterFam.val_eq {p : A.Sp 0} (hp : p ∈ A.O) {t : (A.surf p).S} (ht : t ∉ (A.glued p hp).data.punct) : glueMap A.β A.𝓕.𝔅 A.L (A.𝓕.agrees_parO p) p.1 t = A.L.tgt ((A.glued p hp).data.a t, (A.glued p hp).data.u t) :=
  Prod.ext rfl (emb_glueQ (A.𝓕.agrees_parO p) (hp.2.choose_spec t ht)).symm

end Fam

variable {X : ChartData δ} {K : Type} {𝔛 : PieceInput X K} {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {OΛ : ∀ c, Set (Λ × (X.𝓕.T.F c).𝔡.E)}
  {D : ∀ c, NodalDiscs (X.Y c) (Λ × (X.𝓕.T.F c).𝔡.E) (OΛ c)} {τ₀ : Λ} {Γf Γf' : ∀ c, (X.Y c).S → DiscFamily (Λ × (X.𝓕.T.F c).𝔡.E) (OΛ c)} (S : ∀ c, VaryGluing (X.𝓕.T.F c) (D c) τ₀)
  [CompactSpace Q] [HasProperEmbedding E Q] [Nonempty Q]

/-! ## 2. The members -/

variable (Γf Γf') in
/-- **The members of the families of the pieces**, straightened at the depth `ℓ`. -/
structure PieceInput.IsMember (Θ : RN X.N → RN (stdChoice E Q).N) (ℓ : ℝ) (z : Λ × X.Sp 0) (q : ∀ b, (𝔛.fam b).Sp 0) : Prop where
  par : 𝔛.IsPar S z q
  r : ∀ b, (q b).1.1 = 0
  val : ∀ b, ∀ y ∈ MultiDisks.dom (𝔛.𝓕' b).𝔅.𝒟 (gluePar (q b).1), y ∉ (𝔛.C b).punct → glueMap (𝔛.β' b) (𝔛.𝓕' b).𝔅 (𝔛.L' b) ((𝔛.𝓕' b).agrees_parO (q b)) (q b).1 ((𝔛.fam b).pr (q b) y) =
    pieceVal X.L X.β S (idNodes D) (fun P => stdLoop P.1) Θ Γf Γf' (𝔛.𝓕' b).𝔅 (𝔛.e b) ℓ z y

variable {S} {Θ : RN X.N → RN (stdChoice E Q).N} {ρ L ℓ : ℝ} {z : Λ × X.Sp 0} {hp : z.2 ∈ X.O} {Θr : (NodedSurface.sigma X.Y).S → (X.glued z.2 hp).dom.S} {q : ∀ b, (𝔛.fam b).Sp 0}

variable (𝔛 S Γf) in
/-- On the outer part of the discs of the free punctures the coordinates are not smaller than `ρ`. -/
def PieceInput.IsOuter (ρ : ℝ) (z : Λ × X.Sp 0) : Prop :=
  ∀ b, ∀ y ∈ (𝔛.C b).neg ∪ (𝔛.C b).pos, ∀ x : RawEnd X.B, 𝔛.e b y = x.pt → ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1 ≤ 1 → ρ ≤ ‖rawMap Γf D (rawPar S z) x (expPolar p)‖

theorem tgt_eq {N : ℕ} {I I' : Type} [Fintype I] [Fintype I'] {Y : I → NodalSurface 0} {Y' : I' → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {C : BuildingData H (NodedSurface.sigma Y')} {L : BaseLoops B N} {L' : BaseLoops C N} (h : L'.emb = L.emb) (v : ℝ × Q) : L'.tgt v = L.tgt v :=
  Prod.ext rfl (congrFun h v.2)

theorem tgt_injective {N : ℕ} {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} (L : BaseLoops B N) : Injective L.tgt := fun v w h => by
  have h1 : (L.tgt v).1 = (L.tgt w).1 := congrArg Prod.fst h
  have h2 : (L.tgt v).2 = (L.tgt w).2 := congrArg Prod.snd h
  exact Prod.ext h1 (L.embedding.injective h2)

/-- **The members belong to the domains of the families.** -/
theorem PieceInput.IsMember.mem_O [Finite K] (M : 𝔛.IsMember Γf Γf' S Θ ℓ z q) (h𝔇 : PieceDiscs 𝔛 D Γf Γf') (hΘ : ∀ q, Θ (X.L.emb q) = (stdChoice E Q).emb q) (V : IsValued Γf S ρ L z hp Θr) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hL : 0 ≤ L) (hℓ : Real.exp (-2 * Real.pi * (ℓ + 1)) ≤ ρ) (hbd : 𝔛.IsOuter Γf S ρ z) (b : K)
    (hgood : (∀ m, 0 ≤ (q b).1.1 m) → (∀ y ∈ MultiDisks.dom (𝔛.𝓕' b).𝔅.𝒟 (gluePar (q b).1), y ∉ (𝔛.C b).punct → (glueAt (𝔛.β' b) (𝔛.𝓕' b).𝔅 (𝔛.L' b) ((𝔛.𝓕' b).agrees_parO (q b)) (q b).1 y).2 ∈ range (𝔛.L' b).emb) →
      (glueBuilding (𝔛.β' b) (𝔛.𝓕' b).𝔅 (𝔛.L' b) ((𝔛.𝓕' b).agrees_parO (q b)) (q b).1).IsBuilding 3 (δ.δ 0).δ) : q b ∈ (𝔛.fam b).O := by
  have hr0 : ∀ m, 0 ≤ (q b).1.1 m := fun m => by rw [M.r b]; exact le_rfl
  have key : ∀ t : ((𝔛.fam b).surf (q b)).S, t ∉ (glueBuilding (𝔛.β' b) (𝔛.𝓕' b).𝔅 (𝔛.L' b) ((𝔛.𝓕' b).agrees_parO (q b)) (q b).1).punct → (glueMap (𝔛.β' b) (𝔛.𝓕' b).𝔅 (𝔛.L' b) ((𝔛.𝓕' b).agrees_parO (q b)) (q b).1 t).2 ∈ range (𝔛.L' b).emb := fun t ht => by
    obtain ⟨y, h1, h2, rfl⟩ := 𝔛.exists_rep b V hρ hρ1 hL M.par t
    have hyp : y ∉ (𝔛.C b).punct := fun h => ht ((glueBuilding_mem_punct (M.par.dom b) h2).2 h)
    rw [M.val b y h2 hyp, (𝔛.hL b).emb]
    by_cases hd : ∀ y₀ ∈ (𝔛.C b).neg ∪ (𝔛.C b).pos, ∀ x : RawEnd X.B, 𝔛.e b y₀ = x.pt → ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → ((𝔛.𝓕' b).𝔅.chart y₀).symm ζ = y → ρ ≤ ‖rawMap Γf D (rawPar S z) x ζ‖
    · have h3 := 𝔛.mem_rawDom_piece b h𝔇 V hρ hL M.par h1 fun y₀ hy₀ x hx ζ hζ h => (mul_le_of_le_one_right hρ.le (Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos]))).trans (hd y₀ hy₀ x hx ζ hζ h)
      rw [𝔛.pieceVal_off b h𝔇 hΘ V hℓ hyp h3 hd, V.eq h3 fun h => hyp (((𝔛.hR b).punct y).1 h)]
      exact ⟨_, rfl⟩
    · push Not at hd
      obtain ⟨y₀, hy₀, x, hx, ζ, hζ, rfl, h4⟩ := hd
      have hζ0 : ζ ≠ 0 := by
        rintro rfl
        have h5 := (𝔛.fam b).𝓕.𝔅.isHolChart (Or.inl (mem_punct_of_free hy₀))
        have h6 := ((𝔛.𝓕' b).𝔅.chart y₀).left_inv h5.1.1
        rw [h5.1.2.1] at h6
        exact hyp (h6.symm ▸ mem_punct_of_free hy₀)
      obtain ⟨p, rfl⟩ := General.exists_expPolar hζ0
      rw [𝔛.pieceVal_end b hy₀ hx (hbd b y₀ hy₀ x hx) (norm_expPolar_le_one_iff.1 hζ) h4]
      obtain ⟨v, hv⟩ := strVal_mem_range (S := S) (Γf := Γf) (Γf' := Γf') (Θ := Θ) (ℓ := ℓ) (z := z) (y := x.pt) (hx ▸ ((𝔛.hR b).punct y₀).2 (mem_punct_of_free hy₀)) (fun h => by
        rcases x with x | x
        · exact x.2.2
        · exact absurd x.2 h) (expPolar p)
      rw [hv]; exact ⟨_, rfl⟩
  exact ⟨hr0, hgood hr0 fun y hy hyp => key _ fun h => hyp ((glueBuilding_mem_punct (M.par.dom b) hy).1 h), key⟩

/-! ## 3. The maps -/

/-- The shift of the piece `b`. -/
def PieceInput.shift (𝔛 : PieceInput X K) (z : Λ × X.Sp 0) (b : K) : ℝ := by
  classical exact if h : Nonempty (NodedSurface.sigma (𝔛.Y' b)).S then -gluedShift z.2.1.1 (flo X.hB (𝔛.e b h.some)) else 0

theorem PieceInput.shift_eq (z : Λ × X.Sp 0) (b : K) (y : (NodedSurface.sigma (𝔛.Y' b)).S) : 𝔛.shift z b = -gluedShift z.2.1.1 (flo X.hB (𝔛.e b y)) := by
  have h : Nonempty (NodedSurface.sigma (𝔛.Y' b)).S := ⟨y⟩
  rw [PieceInput.shift, dif_pos h, show flo X.hB (𝔛.e b h.some) = flo X.hB (𝔛.e b y) from Fin.ext (𝔛.floor b _ _)]

/-- The value of `u_z` at the points of a piece. -/
theorem PieceInput.splitV_e (V : IsValued Γf S ρ L z hp Θr) {b : K} {y : (NodedSurface.sigma (𝔛.Y' b)).S} (hy : 𝔛.e b y ∈ (rawPairs X.B (rawConst S z)).dom (rawDiscs S Γf z) (1 / 2 * ρ) univ) (hyp : y ∉ (𝔛.C b).punct) :
    splitV X.L X.β S z (𝔛.e b y) = X.L.tgt ((X.glued z.2 hp).data.a (Θr (𝔛.e b y)) + 𝔛.shift z b, (X.glued z.2 hp).data.u (Θr (𝔛.e b y))) := by
  rw [V.eq hy fun h => hyp (((𝔛.hR b).punct y).1 h), 𝔛.shift_eq z b y]

/-- **The map of a member off the discs of radius `ρ`** at its free punctures. -/
theorem PieceInput.IsMember.val_off [Finite K] (M : 𝔛.IsMember Γf Γf' S Θ ℓ z q) (h𝔇 : PieceDiscs 𝔛 D Γf Γf') (hΘ : ∀ q, Θ (X.L.emb q) = (stdChoice E Q).emb q) (V : IsValued Γf S ρ L z hp Θr) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hL : 0 ≤ L) (hℓ : Real.exp (-2 * Real.pi * (ℓ + 1)) ≤ ρ) {b : K} (hq : q b ∈ (𝔛.fam b).O)
    {t : ((𝔛.fam b).surf (q b)).S} (ht : t ∉ ((𝔛.fam b).glued (q b) hq).data.punct)
    (hd : ∀ y₀ ∈ (𝔛.C b).neg ∪ (𝔛.C b).pos, ∀ x : RawEnd X.B, 𝔛.e b y₀ = x.pt → ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → (𝔛.fam b).pr (q b) (((𝔛.𝓕' b).𝔅.chart y₀).symm ζ) = t → ρ ≤ ‖rawMap Γf D (rawPar S z) x ζ‖) :
    ∃ y, (𝔛.fam b).pr (q b) y = t ∧ 𝔛.e b y ∈ (rawPairs X.B (rawConst S z)).dom (rawDiscs S Γf z) (1 / 2 * ρ) univ ∧
      (((𝔛.fam b).glued (q b) hq).data.a t, ((𝔛.fam b).glued (q b) hq).data.u t) = ((X.glued z.2 hp).data.a (Θr (𝔛.e b y)) + 𝔛.shift z b, (X.glued z.2 hp).data.u (Θr (𝔛.e b y))) := by
  obtain ⟨y, h1, h2, rfl⟩ := 𝔛.exists_rep b V hρ hρ1 hL M.par t
  have hyp : y ∉ (𝔛.C b).punct := fun h => ht ((glueBuilding_mem_punct (M.par.dom b) h2).2 h)
  have hd' : ∀ y₀ ∈ (𝔛.C b).neg ∪ (𝔛.C b).pos, ∀ x : RawEnd X.B, 𝔛.e b y₀ = x.pt → ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → ((𝔛.𝓕' b).𝔅.chart y₀).symm ζ = y → ρ ≤ ‖rawMap Γf D (rawPar S z) x ζ‖ := fun y₀ hy₀ x hx ζ hζ h => hd y₀ hy₀ x hx ζ hζ (congrArg _ h)
  have h3 := 𝔛.mem_rawDom_piece b h𝔇 V hρ hL M.par h1 fun y₀ hy₀ x hx ζ hζ h => (mul_le_of_le_one_right hρ.le (Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos]))).trans (hd' y₀ hy₀ x hx ζ hζ h)
  refine ⟨y, rfl, h3, tgt_injective X.L ?_⟩
  rw [← PieceInput.splitV_e V h3 hyp, ← 𝔛.pieceVal_off b h𝔇 hΘ V hℓ hyp h3 hd', ← M.val b y h2 hyp, ← tgt_eq (𝔛.hL b).emb]
  exact (CenterFam.val_eq hq ht).symm

/-- **The map of a member at a free puncture**, in the coordinate `h_x/ρ`, `ρ = e^{-σ}`: it is straightened at the depth `L`. -/
theorem PieceInput.IsMember.val_end [Finite K] {σ : ℝ} (hσ : 0 ≤ σ) (hL : 0 < L) (M : 𝔛.IsMember Γf Γf' S Θ (L + σ / (2 * Real.pi)) z q) (h𝔇 : PieceDiscs 𝔛 D Γf Γf') (hΘ : ∀ q, Θ (X.L.emb q) = (stdChoice E Q).emb q) (V : IsValued Γf S (Real.exp (-σ)) L z hp Θr) (hbd : 𝔛.IsOuter Γf S (Real.exp (-σ)) z)
    {b : K} (hq : q b ∈ (𝔛.fam b).O) {y₀ : (NodedSurface.sigma (𝔛.Y' b)).S} (hy₀ : y₀ ∈ (𝔛.C b).neg ∪ (𝔛.C b).pos) {x : RawEnd X.B} (hx : 𝔛.e b y₀ = x.pt) {W : ℝ × ℝ → ℝ × Q}
    (hW : ∀ p : ℝ × ℝ, 0 < p.1 → p.1 ≤ L + 3 → 𝔛.e b (((𝔛.𝓕' b).𝔅.chart y₀).symm (rawInv Γf' D (rawPar S z) x ((Real.exp (-σ) : ℝ) * expPolar p))) ∈ (rawPairs X.B (rawConst S z)).dom (rawDiscs S Γf z) (1 / 2 * Real.exp (-σ)) univ →
      W p = ((X.glued z.2 hp).data.a (Θr (𝔛.e b (((𝔛.𝓕' b).𝔅.chart y₀).symm (rawInv Γf' D (rawPar S z) x ((Real.exp (-σ) : ℝ) * expPolar p))))) + 𝔛.shift z b, (X.glued z.2 hp).data.u (Θr (𝔛.e b (((𝔛.𝓕' b).𝔅.chart y₀).symm (rawInv Γf' D (rawPar S z) x ((Real.exp (-σ) : ℝ) * expPolar p)))))))
    {p : ℝ × ℝ} (hp0 : 0 < p.1) :
    (((𝔛.fam b).glued (q b) hq).data.a ((𝔛.fam b).pr (q b) (((𝔛.𝓕' b).𝔅.chart y₀).symm (rawInv Γf' D (rawPar S z) x ((Real.exp (-σ) : ℝ) * expPolar p)))), ((𝔛.fam b).glued (q b) hq).data.u ((𝔛.fam b).pr (q b) (((𝔛.𝓕' b).𝔅.chart y₀).symm (rawInv Γf' D (rawPar S z) x ((Real.exp (-σ) : ℝ) * expPolar p))))) =
      stdRho (((𝔛.fam b).glued (q b) hq).data.orbit ((𝔛.fam b).pr (q b) y₀)) (endSign ((𝔛.fam b).glued (q b) hq).data ((𝔛.fam b).pr (q b) y₀)) L W p := by
  have hρ := Real.exp_pos (-σ)
  have hyp₀ := mem_punct_of_free hy₀
  have hgm := isDiscMap_raw (𝓕 := X.𝓕) (D := D) Γf Γf' V.mem h𝔇.inv
  have hnorm : ∀ p : ℝ × ℝ, ‖((Real.exp (-σ) : ℝ) : ℂ) * expPolar p‖ = Real.exp (-σ) * Real.exp (-2 * Real.pi * p.1) := fun p => by
    rw [norm_mul, General.norm_expPolar', Complex.norm_real, Real.norm_of_nonneg hρ.le]
  have hlt : ∀ p : ℝ × ℝ, 0 < p.1 → ‖((Real.exp (-σ) : ℝ) : ℂ) * expPolar p‖ < Real.exp (-σ) := fun p hp => by
    rw [hnorm]; exact mul_lt_of_lt_one_right hρ (Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos]))
  have hσ1 : Real.exp (-σ) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  obtain ⟨-, hl, hr⟩ := h𝔇.rawInv V.mem x
  have hin : ∀ p : ℝ × ℝ, 0 < p.1 → ‖rawInv Γf' D (rawPar S z) x ((Real.exp (-σ) : ℝ) * expPolar p)‖ < 1 := fun p hp => (hgm x).lt_of (by rw [hr]; exact (hlt p hp).trans_le hσ1)
  have hne : ∀ p : ℝ × ℝ, rawInv Γf' D (rawPar S z) x ((Real.exp (-σ) : ℝ) * expPolar p) ≠ 0 := fun p h => by
    have h1 := hr ((Real.exp (-σ) : ℝ) * expPolar p)
    rw [h, (hgm x).zero] at h1
    have h2 := hnorm p
    rw [← h1, norm_zero] at h2
    exact absurd h2.symm (by positivity)
  have hnp : ∀ p : ℝ × ℝ, 0 < p.1 → ((𝔛.𝓕' b).𝔅.chart y₀).symm (rawInv Γf' D (rawPar S z) x ((Real.exp (-σ) : ℝ) * expPolar p)) ∉ (𝔛.C b).punct := fun p hp => (𝔛.fam b).symm_notMem_punct hy₀ (hin p hp).le (hne p)
  have he : ∀ p : ℝ × ℝ, 0 < p.1 → 𝔛.e b (((𝔛.𝓕' b).𝔅.chart y₀).symm (rawInv Γf' D (rawPar S z) x ((Real.exp (-σ) : ℝ) * expPolar p))) = (X.𝓕.𝔅.chart x.pt).symm (rawInv Γf' D (rawPar S z) x ((Real.exp (-σ) : ℝ) * expPolar p)) := fun p hp => 𝔛.e_symm b (Or.inl hyp₀) hx (hin p hp).le
  have hraw : ∀ p : ℝ × ℝ, 0 < p.1 → p.1 ≤ L + 3 → 𝔛.e b (((𝔛.𝓕' b).𝔅.chart y₀).symm (rawInv Γf' D (rawPar S z) x ((Real.exp (-σ) : ℝ) * expPolar p))) ∈ (rawPairs X.B (rawConst S z)).dom (rawDiscs S Γf z) (1 / 2 * Real.exp (-σ)) univ := fun p h1 h2 => by
    rw [he p h1]
    refine mem_rawDom_disc S V.mem h𝔇.inv (hin p h1) fun _ => ?_
    rw [hr, hnorm]
    refine (V.c_lt hρ x).trans_le (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hρ.le) (by positivity))
    nlinarith [Real.pi_pos]
  -- the point as a point of the disc
  have hdm : ((𝔛.𝓕' b).𝔅.chart y₀).symm (rawInv Γf' D (rawPar S z) x ((Real.exp (-σ) : ℝ) * expPolar p)) ∈ MultiDisks.dom (𝔛.𝓕' b).𝔅.𝒟 (gluePar (q b).1) := (𝔛.fam b).symm_mem_dom hy₀ (hin p hp0).le _
  have hnt : (𝔛.fam b).pr (q b) (((𝔛.𝓕' b).𝔅.chart y₀).symm (rawInv Γf' D (rawPar S z) x ((Real.exp (-σ) : ℝ) * expPolar p))) ∉ ((𝔛.fam b).glued (q b) hq).data.punct := fun h => hnp p hp0 ((glueBuilding_mem_punct (M.par.dom b) hdm).1 h)
  have hstr := strVal_end (S := S) (Θ := Θ) hΘ V.mem h𝔇.inv hL hσ (x := x) (hx ▸ ((𝔛.hR b).punct y₀).2 hyp₀) (W := W) (fun p' h1 h2 => by
    rw [← he p' h1, PieceInput.splitV_e V (hraw p' h1 h2) (hnp p' h1), hW p' h1 h2 (hraw p' h1 h2)]) hp0 (hr ((Real.exp (-σ) : ℝ) * expPolar p))
  have hpv : pieceVal X.L X.β S (idNodes D) (fun P => stdLoop P.1) Θ Γf Γf' (𝔛.𝓕' b).𝔅 (𝔛.e b) (L + σ / (2 * Real.pi)) z (((𝔛.𝓕' b).𝔅.chart y₀).symm (rawInv Γf' D (rawPar S z) x ((Real.exp (-σ) : ℝ) * expPolar p))) =
      strVal X.L X.β S (fun P => stdLoop P.1) Θ Γf Γf' (L + σ / (2 * Real.pi)) z x.pt (rawInv Γf' D (rawPar S z) x ((Real.exp (-σ) : ℝ) * expPolar p)) := by
    obtain ⟨p', hp'⟩ := General.exists_expPolar (hne p)
    have h1 : ‖rawMap Γf D (rawPar S z) x (expPolar p')‖ < Real.exp (-σ) := by rw [hp', hr]; exact hlt p hp0
    have h2 := hin p hp0
    rw [← hp'] at h2 ⊢
    exact 𝔛.pieceVal_end b hy₀ hx (hbd b y₀ hy₀ x hx) (norm_expPolar_le_one_iff.1 h2.le) h1
  have horb : ((𝔛.fam b).glued (q b) hq).data.orbit ((𝔛.fam b).pr (q b) y₀) = X.B.orbit x.pt := by
    refine (glueBuilding_orbit (MultiDisks.core_subset_dom ((𝔛.fam b).free_mem_core hy₀ (q b)))).trans ?_
    rw [← hx]; exact (𝔛.hR b).orbit y₀
  have hsgn : endSign ((𝔛.fam b).glued (q b) hq).data ((𝔛.fam b).pr (q b) y₀) = endSgn X.B x.pt := by
    rw [← hx]
    rcases hy₀ with h | h
    · exact (if_pos (show (𝔛.fam b).pr (q b) y₀ ∈ ((𝔛.fam b).glued (q b) hq).data.neg from ⟨y₀, h, rfl⟩)).trans (if_neg fun h1 => Set.disjoint_left.1 X.hB.disjoint_punct h1 (((𝔛.hR b).negAll y₀).2 (Or.inl h))).symm
    · exact (if_neg fun h1 => Set.disjoint_left.1 ((𝔛.fam b).glued (q b) hq).isBuilding.neg_pos h1 ⟨y₀, h, rfl⟩).trans (if_pos (((𝔛.hR b).posAll y₀).2 (Or.inl h))).symm
  rw [horb, hsgn]
  refine tgt_injective X.L ?_
  rw [← hstr, ← hpv, ← M.val b _ hdm (hnp p hp0), ← tgt_eq (𝔛.hL b).emb]
  exact (CenterFam.val_eq hq hnt).symm

end SFT.Perturbation
