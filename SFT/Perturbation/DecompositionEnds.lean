import SFT.Perturbation.DecompositionGluedValue

/-!
# The straightened map at an end

Source: Eliashberg–Givental–Hofer, *Introduction to symplectic field theory*, 1.6; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8, 12 and 13.

* `mem_rawDom_disc`: the points of a disc whose coordinate is not small belong to the part of the surface which is used.
* `eventually_sumVal`: on this part the two forms of `u_z` agree.
* `endCoord_eq`, `strVal_eq_splitV`: the coordinate at an end; for small `s` the straightened map is `u_z`.
* **`strVal_end`**: in the coordinate `h/ρ`, `ρ = e^{-σ}`, the map which is straightened at the depth `L + σ/2π` in the coordinate `h` is `ρ_L(u_z)`.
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
  {X : ChartData δ} {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {OΛ : ∀ c, Set (Λ × (X.𝓕.T.F c).𝔡.E)}
  {D : ∀ c, NodalDiscs (X.Y c) (Λ × (X.𝓕.T.F c).𝔡.E) (OΛ c)} {τ₀ : Λ} {Γf Γf' : ∀ c, (X.Y c).S → DiscFamily (Λ × (X.𝓕.T.F c).𝔡.E) (OΛ c)} (S : ∀ c, VaryGluing (X.𝓕.T.F c) (D c) τ₀)

theorem flo_symm {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} (hB : B.IsBuilding 3 (δ.δ 0).δ) (𝔅 : BuildingDisks B) (x : RawEnd B) {w : ℂ} (hw : ‖w‖ ≤ 1) : flo hB ((𝔅.chart x.pt).symm w) = flo hB x.pt :=
  Fin.ext (hB.floor_const.apply_eq_of_isPreconnected ((convex_closedBall (0 : ℂ) 1).isPreconnected.image _ ((𝔅.chart _).continuousOn_symm.mono (𝔅.isHolChart x.pt_mem).2))
    ⟨w, mem_closedBall_zero_iff.2 hw, rfl⟩ (𝔅.mem_disc x.pt_mem))

/-- The nodes at which the coordinates are not changed. -/
def idNodes (D : ∀ c, NodalDiscs (X.Y c) (Λ × (X.𝓕.T.F c).𝔡.E) (OΛ c)) (c : X.I) : Set (X.Y c).nodes := {ν | ∀ x : nodalPts (X.Y c), nodeOf x = ν → ∀ w ∈ OΛ c, ∀ z, ((D c).Γ x).G (w, z) = z}

/-- **The points of a disc whose coordinate is not small belong to the part which is used.** -/
theorem mem_rawDom_disc {z : Λ × X.Sp 0} (hO : ∀ c, rawPar S z c ∈ OΛ c) (hΓ : ∀ c x, ∀ w ∈ OΛ c, ∀ z, (Γf c x).G (w, (Γf' c x).G (w, z)) = z ∧ (Γf' c x).G (w, (Γf c x).G (w, z)) = z) {R : ℝ} {x : RawEnd X.B} {w : ℂ} (hw : ‖w‖ < 1)
    (h : (rawPairs X.B (rawConst S z)).c x ≠ 0 → ‖(rawPairs X.B (rawConst S z)).c x‖ < R * ‖rawMap Γf D (rawPar S z) x w‖) : (X.𝓕.𝔅.chart x.pt).symm w ∈ (rawPairs X.B (rawConst S z)).dom (rawDiscs S Γf z) R univ := by
  have hgm := isDiscMap_raw (𝓕 := X.𝓕) (D := D) Γf Γf' hO hΓ
  have hdisc := isDiscs_discsAt (𝔅 := X.𝓕.𝔅) (RawEnd.pt_mem (B := X.B)) (RawEnd.pt_injective X.hB) hgm
  refine ⟨mem_univ _, fun x' _ h0 hx' => ?_⟩
  obtain rfl : x' = x := hdisc.disj _ (mem_univ _) _ (mem_univ _) _ hx' ((mem_discsAt_iff RawEnd.pt_mem).2 ⟨w, hw, rfl⟩)
  exact (h h0).trans_eq (congrArg (fun u => R * ‖u‖) (discsAt_h (g := rawMap Γf D (rawPar S z)) RawEnd.pt_mem hw.le).symm)

/-- **On the part which is used `sumVal` is `splitV`.** -/
theorem eventually_sumVal {R : ℝ} (hR : ∀ c, R ≤ (S c).r) : ∀ᶠ z : Λ × X.Sp 0 in 𝓝 (τ₀, X.center), ∀ y ∈ (rawPairs X.B (rawConst S z)).dom (rawDiscs S Γf z) R univ, sumVal X.L X.β S (idNodes D) z y = splitV X.L X.β S z y := by
  filter_upwards [eventually_all.2 fun c => (tendsto_splitPar (𝓕 := X.𝓕) (τ₀ := τ₀) X.v₀ c).eventually (S c).eventually_partGood] with z a y hy
  obtain ⟨c, q⟩ := y
  refine partVal_eq (S c) (A := idNodes D c) (fun x hx => hx x rfl) (a c) fun x hx hxd => ?_
  have h1 := hy.2 (.inl ⟨c, x⟩) ⟨_, rfl⟩ ((S c).cst_ne.2 hx) ((mem_rawDiscs (hB := X.hB) (D := D) (w := rawPar S z) Γf).2 ⟨rfl, hxd⟩)
  refine h1.trans_le ((mul_le_mul_of_nonneg_right (hR c) (norm_nonneg _)).trans_eq ?_)
  exact congrArg (fun u => (S c).r * ‖u‖) (rawDiscs_h (hB := X.hB) Γf)

variable (Γf) in
/-- The coordinate at an end. -/
theorem endCoord_eq (w : ∀ c, Λ × (X.𝓕.T.F c).𝔡.E) (x : RawEnd X.B) (ζ : ℂ) : endCoord (B := X.B) D Γf x.pt.1 x.pt.2 (w x.pt.1) ζ = rawMap Γf D w x ζ := by
  rcases x with ⟨c, x⟩ | ⟨⟨c, x⟩, hx⟩
  · have h1 : (⟨c, x.1⟩ : (NodedSurface.sigma X.Y).S) ∉ X.B.neg ∪ X.B.pos := fun h => Set.disjoint_left.1 X.hB.free_nodal (h.elim (fun h => Or.inl (Or.inl h)) Or.inr) (mem_nodalPts_sigma.2 x.2)
    change endCoord (B := X.B) D Γf c x.1 (w c) ζ = _
    rw [endCoord, if_neg h1, dif_pos x.2]; rfl
  · change endCoord (B := X.B) D Γf c x (w c) ζ = _
    exact (if_pos hx).trans rfl

variable [CompactSpace Q] {C : StdChoice E Q} (G : ∀ P : orbits H, StdLoop C P.1) {Θ : RN X.N → RN C.N}

/-- **For small `s` the straightened map is `u_z`.** -/
theorem strVal_eq_splitV (hΘ : ∀ q, Θ (X.L.emb q) = C.emb q) {z : Λ × X.Sp 0} (hO : ∀ c, rawPar S z c ∈ OΛ c) (hΓ : ∀ c x, ∀ w ∈ OΛ c, ∀ z, (Γf c x).G (w, (Γf' c x).G (w, z)) = z ∧ (Γf' c x).G (w, (Γf c x).G (w, z)) = z)
    {ℓ : ℝ} {x : RawEnd X.B} (hx : x.pt ∈ X.B.punct) {p : ℝ × ℝ} (hp : 0 ≤ p.1) (h : Real.exp (-2 * Real.pi * (ℓ + 1)) ≤ ‖rawMap Γf D (rawPar S z) x (expPolar p)‖)
    (hv : (splitV X.L X.β S z ((X.𝓕.𝔅.chart x.pt).symm (expPolar p))).2 ∈ range X.L.emb) : strVal X.L X.β S G Θ Γf Γf' ℓ z x.pt (expPolar p) = splitV X.L X.β S z ((X.𝓕.𝔅.chart x.pt).symm (expPolar p)) := by
  have hn : ‖expPolar p‖ ≤ 1 := mem_closedBall_zero_iff.1 (expPolar_mem_ball hp)
  have hf := flo_symm X.hB X.𝓕.𝔅 x hn
  have hc : ∃ q : (X.Y x.pt.1).S, (X.𝓕.𝔅.chart x.pt).symm (expPolar p) = ⟨x.pt.1, q⟩ := by
    rcases x with ⟨c, x⟩ | ⟨⟨c, x⟩, hxf⟩
    · exact ⟨_, symm_rawEnd X.hB X.𝓕.𝔅 x _⟩
    · exact ⟨_, (congrArg (fun ψ : OpenPartialHomeomorph (NodedSurface.sigma X.Y).S ℂ => ψ.symm (expPolar p)) (chart_free hxf)).trans (pieceChart_free_symm X.𝓕.𝔅 hxf (expPolar_mem_ball hp)).2.symm⟩
  obtain ⟨q, hq⟩ := hc
  have h1 := strVal_eq (L := X.L) (β := X.β) S G Θ Γf Γf' X.hB hΓ (ℓ := ℓ) (z := z) (c := x.pt.1) (x := x.pt.2) hx (hO _) hp ((endCoord_eq Γf (rawPar S z) x _).symm ▸ h) hq.symm
  rw [hq] at hf hv ⊢
  have h2 : splitVal X.L X.β (S x.pt.1) (flo X.hB x.pt) z q = splitV X.L X.β S z ⟨x.pt.1, q⟩ := by rw [← hf]; rfl
  obtain ⟨u, hu⟩ := hv
  refine h1.trans ?_
  change X.L.tgt ((splitVal X.L X.β (S x.pt.1) (flo X.hB x.pt) z q).1, C.ret (Θ (splitVal X.L X.β (S x.pt.1) (flo X.hB x.pt) z q).2)) = _
  rw [h2, ← hu, hΘ, C.ret_emb]
  exact Prod.ext rfl hu

theorem expPolar_shift (σ : ℝ) (p : ℝ × ℝ) : expPolar (p.1 + σ / (2 * Real.pi), p.2) = (Real.exp (-σ) : ℝ) * expPolar p := by
  rw [expPolar, expPolar, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  have : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  field_simp
  ring

variable [HasProperEmbedding E Q] [Nonempty Q]

/-- **The straightened map in the coordinate `h_x/ρ`**, `ρ = e^{-σ}`: it is `ρ_L` of the map `u_z` in this coordinate. -/
theorem strVal_end {Θ : RN X.N → RN (stdChoice E Q).N} (hΘ : ∀ q, Θ (X.L.emb q) = (stdChoice E Q).emb q) {z : Λ × X.Sp 0} (hO : ∀ c, rawPar S z c ∈ OΛ c) (hΓ : ∀ c x, ∀ w ∈ OΛ c, ∀ z, (Γf c x).G (w, (Γf' c x).G (w, z)) = z ∧ (Γf' c x).G (w, (Γf c x).G (w, z)) = z)
    {L σ : ℝ} (hL : 0 < L) (hσ : 0 ≤ σ) {x : RawEnd X.B} (hx : x.pt ∈ X.B.punct) {W : ℝ × ℝ → ℝ × Q} (hW : ∀ p : ℝ × ℝ, 0 < p.1 → p.1 ≤ L + 3 → splitV X.L X.β S z ((X.𝓕.𝔅.chart x.pt).symm (rawInv Γf' D (rawPar S z) x ((Real.exp (-σ) : ℝ) * expPolar p))) = X.L.tgt (W p))
    {p : ℝ × ℝ} (hp : 0 < p.1) {w : ℂ} (hw : rawMap Γf D (rawPar S z) x w = (Real.exp (-σ) : ℝ) * expPolar p) :
    strVal X.L X.β S (fun P => stdLoop P.1) Θ Γf Γf' (L + σ / (2 * Real.pi)) z x.pt w = X.L.tgt (stdRho (X.B.orbit x.pt) (endSgn X.B x.pt) L W p) := by
  obtain ⟨P, hP⟩ := X.hB.exists_orbit hx
  have hgm := isDiscMap_raw (𝓕 := X.𝓕) (D := D) Γf Γf' hO hΓ
  have hinv : ∀ η : ℂ, ‖η‖ < 1 → ‖rawInv Γf' D (rawPar S z) x η‖ < 1 := fun η hη => by
    obtain ⟨ζ, h1, rfl⟩ := (hgm x).onto η hη
    have h2 : rawInv Γf' D (rawPar S z) x (rawMap Γf D (rawPar S z) x ζ) = ζ := by
      rcases x with x | y
      · exact (D x.1).left x.2 _ (hO _) ζ
      · exact (hΓ y.1.1 y.1.2 _ (hO _) ζ).2
    rw [h2]; exact h1
  have hρ : ∀ p : ℝ × ℝ, 0 < p.1 → ‖((Real.exp (-σ) : ℝ) : ℂ) * expPolar p‖ < 1 := fun p hp => by
    rw [norm_mul, General.norm_expPolar', Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add, Real.exp_lt_one_iff]
    nlinarith [Real.pi_pos]
  -- the general step
  have key : ∀ v : ℂ → ℝ × Q, (∀ η : ℂ, ‖η‖ < 1 → v η = ((splitV X.L X.β S z ((X.𝓕.𝔅.chart x.pt).symm (rawInv Γf' D (rawPar S z) x η))).1, (stdChoice E Q).ret (Θ (splitV X.L X.β S z ((X.𝓕.𝔅.chart x.pt).symm (rawInv Γf' D (rawPar S z) x η))).2))) →
      rhoZ (fun P => stdLoop P.1) (X.B.orbit x.pt) (endSgn X.B x.pt) (L + σ / (2 * Real.pi)) v (rawMap Γf D (rawPar S z) x w) = stdRho (X.B.orbit x.pt) (endSgn X.B x.pt) L W p := fun v hv => by
    rw [hw, ← expPolar_shift, hP, rhoZ_scale]
    refine stdRho_congr_pos _ _ hL (fun p' h1 h2 => ?_) hp
    rw [expPolar_shift, hv _ (hρ p' h1), hW p' h1 h2]
    change ((W p').1, (stdChoice E Q).ret (Θ (X.L.emb (W p').2))) = W p'
    rw [hΘ, (stdChoice E Q).ret_emb]
  rcases x with ⟨c, x⟩ | ⟨⟨c, x⟩, hxf⟩
  · have h1 : (⟨c, x.1⟩ : (NodedSurface.sigma X.Y).S) ∉ X.B.neg ∪ X.B.pos := fun h => Set.disjoint_left.1 X.hB.free_nodal (h.elim (fun h => Or.inl (Or.inl h)) Or.inr) (mem_nodalPts_sigma.2 x.2)
    change strVal X.L X.β S (fun P => stdLoop P.1) Θ Γf Γf' (L + σ / (2 * Real.pi)) z ⟨c, x.1⟩ w = _
    rw [strVal, dif_neg h1, dif_pos x.2]
    refine congrArg X.L.tgt (key _ fun η hη => ?_)
    have h2 := hinv η hη
    have h3 : (X.𝓕.𝔅.chart (RawEnd.pt (B := X.B) (.inl ⟨c, x⟩))).symm (rawInv Γf' D (rawPar S z) (.inl ⟨c, x⟩) η) = ⟨c, (X.𝓕.T.F c).𝒟.pt x (((D c).Γ' x).G (rawPar S z c, η))⟩ := by
      have h4 := symm_rawEnd X.hB X.𝓕.𝔅 x (((D c).Γ' x).G (rawPar S z c, η))
      rw [X.𝓕.discs c] at h4; exact h4
    have h5 := flo_symm X.hB X.𝓕.𝔅 (.inl ⟨c, x⟩) h2.le
    rw [h3] at h5 ⊢
    change ((splitVal X.L X.β (S c) (flo X.hB ⟨c, x.1⟩) z _).1, (stdChoice E Q).ret (Θ (splitVal X.L X.β (S c) (flo X.hB ⟨c, x.1⟩) z _).2)) = _
    change flo X.hB ⟨c, _⟩ = flo X.hB ⟨c, x.1⟩ at h5
    rw [← h5]; rfl
  · change strVal X.L X.β S (fun P => stdLoop P.1) Θ Γf Γf' (L + σ / (2 * Real.pi)) z ⟨c, x⟩ w = _
    refine (dif_pos hxf).trans ?_
    refine congrArg X.L.tgt (key _ fun η hη => ?_)
    have h2 := hinv η hη
    have h3 : (X.𝓕.𝔅.chart (RawEnd.pt (B := X.B) (.inr ⟨⟨c, x⟩, hxf⟩))).symm (rawInv Γf' D (rawPar S z) (.inr ⟨⟨c, x⟩, hxf⟩) η) = ⟨c, (pieceChart c (X.𝓕.𝔅.free _ hxf)).symm ((Γf' c x).G (rawPar S z c, η))⟩ := by
      refine Eq.trans ?_ (pieceChart_free_symm X.𝓕.𝔅 hxf (mem_closedBall_zero_iff.2 h2.le)).2.symm
      exact congrArg (fun ψ : OpenPartialHomeomorph (NodedSurface.sigma X.Y).S ℂ => ψ.symm _) (chart_free hxf)
    have h5 := flo_symm X.hB X.𝓕.𝔅 (.inr ⟨⟨c, x⟩, hxf⟩) h2.le
    rw [h3] at h5 ⊢
    change ((splitVal X.L X.β (S c) (flo X.hB ⟨c, x⟩) z _).1, (stdChoice E Q).ret (Θ (splitVal X.L X.β (S c) (flo X.hB ⟨c, x⟩) z _).2)) = _
    change flo X.hB ⟨c, _⟩ = flo X.hB ⟨c, x⟩ at h5
    rw [← h5]; rfl

end SFT.Perturbation
