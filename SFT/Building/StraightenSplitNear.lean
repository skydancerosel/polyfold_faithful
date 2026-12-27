import SFT.Building.StraightenSplitRaw
import SFT.Building.StraightenPieceLiftMap
import SFT.Building.StraightenSplitParts

/-!
# Decomposition of glued surfaces, 14: the gluing of all pieces near the centre

Source: Eliashberg–Givental–Hofer, *Introduction to symplectic field theory*, 1.6; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8, 12 and 13.

`Θ` is the map of `exists_rawGluing`: it maps the surface `S = ⨆ Y_c` of `B` onto the domain of the glued building. `RawTo z y q` says that `Θ(y) = [q]`.

* **`eventually_rawTo`**: for a compact set `C` off the nodal points and an open set `V ⊇ C`, `Θ(y) = [q]` with `q ∈ V`, for all `y ∈ C`, near the centre.
* `eventually_rawTo_mark`, `eventually_rawTo_node`: `Θ(y) = [y]` at the marked points, the free punctures, and the nodal points which are not glued.
* `eventually_mem_rawDom`: compact sets off the nodal points lie in the part of `S` which is used.
* `rawConst_eq_zero_iff`: the constant of a nodal pair is `0` if and only if the pair is not glued.
* `exists_holFun_raw`: the coordinates in the discs are holomorphic for `j(v')`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface BuildingFamily

variable {E₀ : Type} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E₀ Q] [IsManifold 𝓘(ℝ, E₀) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E₀ Q n} {J : H.CompatibleJ} {I : Type} [Fintype I] {Y : I → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {δ : WeightSequence J} {hB : B.IsBuilding 3 (δ.δ 0).δ} {P F₀ : Set (NodedSurface.sigma Y).S}
  {𝓕 : BuildingFamily B P F₀} {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {OΛ : ∀ c, Set (Λ × (𝓕.T.F c).𝔡.E)}
  {D : ∀ c, NodalDiscs (Y c) (Λ × (𝓕.T.F c).𝔡.E) (OΛ c)} {τ₀ : Λ}
  (S : ∀ c, VaryGluing (𝓕.T.F c) (D c) τ₀) (Γf Γf' : ∀ c, (Y c).S → DiscFamily (Λ × (𝓕.T.F c).𝔡.E) (OΛ c))

/-- **The point `q` of `S` represents the image of `y`** under the maps `ϑ_c`. -/
def RawTo (z : Λ × (𝓕.PSp N hB) 0) (y q : (NodedSurface.sigma Y).S) : Prop :=
  ∃ c y' q', y = ⟨c, y'⟩ ∧ q = ⟨c, q'⟩ ∧ (𝓕.T.F c).𝒟.proj ((𝓕.T.F c).c .exponential ((S c).o (splitPar 𝓕 c z))) q' = (S c).map (splitPar 𝓕 c z) y'

theorem RawTo.eq {z : Λ × (𝓕.PSp N hB) 0} {T : Type} {Θ : (NodedSurface.sigma Y).S → T} {pr : (NodedSurface.sigma Y).S → T}
    (hΘ : ∀ c q q', (𝓕.T.F c).𝒟.proj ((𝓕.T.F c).c .exponential ((S c).o (splitPar 𝓕 c z))) q' = (S c).map (splitPar 𝓕 c z) q → Θ ⟨c, q⟩ = pr ⟨c, q'⟩) {y q : (NodedSurface.sigma Y).S} (h : RawTo S z y q) : Θ y = pr q := by
  obtain ⟨c, y', q', rfl, rfl, h⟩ := h
  exact hΘ c y' q' h

theorem tendsto_splitPar (v₀ : (ZSp δ hB N) 0) (c : I) : Tendsto (splitPar (Λ := Λ) 𝓕 c) (𝓝 (τ₀, 𝓕.pZero N hB v₀)) (𝓝 (τ₀, 0)) := by
  have e0 : splitPar 𝓕 c (τ₀, 𝓕.pZero N hB v₀) = (τ₀, 0) := Prod.ext rfl (𝓕.famPar_zero v₀ c)
  have := (continuousAt_splitPar (Λ := Λ) (c := c) (τ₀ := τ₀) (center_glueReg (𝓕 := 𝓕) v₀).mem).tendsto
  rwa [e0] at this

theorem tendsto_rawPar (v₀ : (ZSp δ hB N) 0) (c : I) : Tendsto (fun z => rawPar S z c) (𝓝 (τ₀, 𝓕.pZero N hB v₀)) (𝓝 (τ₀, 0)) := by
  have h1 : ContinuousAt (fun y : Λ × (𝓕.T.F c).Param => (y.1, (S c).v y)) (τ₀, 0) := continuousAt_fst.prodMk (contDiffAt_snd.comp _ (S c).smooth.self_of_nhds).continuousAt
  have h2 := h1.tendsto.comp (tendsto_splitPar (𝓕 := 𝓕) (τ₀ := τ₀) v₀ c)
  have h3 : (S c).v (τ₀, 0) = 0 := ((S c).ident.self_of_nhds rfl).2
  rw [h3] at h2; exact h2

/-- **Points off the nodal points are moved little.** -/
theorem eventually_rawTo (v₀ : (ZSp δ hB N) 0) {C V : Set (NodedSurface.sigma Y).S} (hC : IsCompact C) (hCn : ∀ q ∈ C, q ∉ (NodedSurface.sigma Y).nodalPts) (hV : IsOpen V) (hCV : C ⊆ V) :
    ∀ᶠ z in 𝓝 (τ₀, 𝓕.pZero N hB v₀), ∀ y ∈ C, ∃ q ∈ V, RawTo S z y q := by
  obtain ⟨r₀, hr, hr1, hr2⟩ := exists_core_radius 𝓕 hC hCn
  choose th t1 t2 t3 using fun c => (S c).core r₀ hr hr1
  have h1 : ∀ᶠ z in 𝓝 (τ₀, 𝓕.pZero N hB v₀), ∀ y ∈ C, (⟨y.1, th y.1 (splitPar 𝓕 y.1 z, y.2)⟩ : (NodedSurface.sigma Y).S) ∈ V := by
    refine hC.eventually_forall_of_forall_eventually (P := fun (z : Λ × (𝓕.PSp N hB) 0) (y : (NodedSurface.sigma Y).S) => (⟨y.1, th y.1 (splitPar 𝓕 y.1 z, y.2)⟩ : (NodedSurface.sigma Y).S) ∈ V) fun y₀ hy₀ => ?_
    obtain ⟨c, y₀⟩ := y₀
    have k1 : ContinuousAt (th c) ((τ₀, 0), y₀) := ((t1 c).self_of_nhds y₀ (hr2 _ hy₀)).1.continuousAt
    have k2 : th c ((τ₀, 0), y₀) = y₀ := (t3 c).self_of_nhds rfl y₀ (hr2 _ hy₀)
    have k3 : Tendsto (fun w : (Λ × (𝓕.PSp N hB) 0) × (Y c).S => (splitPar 𝓕 c w.1, w.2)) (𝓝 ((τ₀, 𝓕.pZero N hB v₀), y₀)) (𝓝 ((τ₀, 0), y₀)) :=
      ((tendsto_splitPar (𝓕 := 𝓕) (τ₀ := τ₀) v₀ c).comp (continuous_fst.tendsto _)).prodMk_nhds (continuous_snd.tendsto _)
    have k4 := k1.tendsto.comp k3
    rw [k2] at k4
    have k5 : Tendsto (fun w : (Λ × (𝓕.PSp N hB) 0) × (Y c).S => (⟨c, th c (splitPar 𝓕 c w.1, w.2)⟩ : (NodedSurface.sigma Y).S)) (𝓝 ((τ₀, 𝓕.pZero N hB v₀), y₀)) (𝓝 ⟨c, y₀⟩) :=
      ((isOpenEmbedding_pieceMk (Y := Y) c).continuous.tendsto y₀).comp k4
    exact Perturbation.nhds_piece (p := fun w : (Λ × (𝓕.PSp N hB) 0) × (NodedSurface.sigma Y).S => (⟨w.2.1, th w.2.1 (splitPar 𝓕 w.2.1 w.1, w.2.2)⟩ : (NodedSurface.sigma Y).S) ∈ V) (k5.eventually (hV.mem_nhds (hCV hy₀)))
  filter_upwards [h1, eventually_all.2 fun c => (tendsto_splitPar (𝓕 := 𝓕) (τ₀ := τ₀) v₀ c).eventually (t1 c)] with z a1 a2 y hy
  exact ⟨_, a1 y hy, y.1, y.2, _, rfl, rfl, (a2 y.1 y.2 (hr2 y hy)).2.2.2.1⟩

/-- Marked points and free punctures are not moved. -/
theorem eventually_rawTo_mark (v₀ : (ZSp δ hB N) 0) : ∀ᶠ z in 𝓝 (τ₀, 𝓕.pZero N hB v₀), ∀ y ∈ B.neg ∪ B.mark ∪ B.pos, RawTo S z y y := by
  filter_upwards [eventually_all.2 fun c => (tendsto_splitPar (𝓕 := 𝓕) (τ₀ := τ₀) v₀ c).eventually (S c).mark] with z a y hy
  exact ⟨y.1, y.2, y.2, rfl, rfl, ((a y.1 y.2 (mem_marks_markedPieces.2 (Or.inl hy))).2).symm⟩

theorem famPar_fst {p : (𝓕.PSp N hB) 0} (h : GlueReg p.1) {c : I} (x : nodalPts (Y c)) : (𝓕.famPar p c).1 (nodeOf x) = 0 ↔ (gluePar p.1 c).at' x = 0 := by
  rw [h.at_eq c x, gluingConst_eq_zero_iff]
  change glPar p.1 (Sym2.map (Sigma.mk c) (nodeOf x).1) = 0 ↔ _
  rw [nodeOf_eq]; rfl

/-- Nodal points which are not glued are not moved. -/
theorem eventually_rawTo_node (v₀ : (ZSp δ hB N) 0) : ∀ᶠ z in 𝓝 (τ₀, 𝓕.pZero N hB v₀), ∀ c (x : nodalPts (Y c)), (gluePar z.2.1 c).at' x = 0 → RawTo S z ⟨c, x.1⟩ ⟨c, x.1⟩ := by
  have hg : ∀ᶠ z : Λ × (𝓕.PSp N hB) 0 in 𝓝 (τ₀, 𝓕.pZero N hB v₀), GlueReg z.2.1 := ((continuous_fst.comp continuous_snd).tendsto (τ₀, 𝓕.pZero N hB v₀)).eventually (center_glueReg v₀).eventually
  filter_upwards [hg, eventually_all.2 fun c => (tendsto_splitPar (𝓕 := 𝓕) (τ₀ := τ₀) v₀ c).eventually (S c).node] with z h a c x h0
  exact ⟨c, x.1, x.1, rfl, rfl, ((a c x ((famPar_fst h x).2 h0)).2).symm⟩

/-- **The constants are `0` exactly at the nodal pairs which are not glued.** -/
theorem eventually_rawConst_iff (v₀ : (ZSp δ hB N) 0) : ∀ᶠ z in 𝓝 (τ₀, 𝓕.pZero N hB v₀), ∀ c (x : nodalPts (Y c)), rawConst S z c (nodeOf x) = 0 ↔ (gluePar z.2.1 c).at' x = 0 := by
  have hg : ∀ᶠ z : Λ × (𝓕.PSp N hB) 0 in 𝓝 (τ₀, 𝓕.pZero N hB v₀), GlueReg z.2.1 := ((continuous_fst.comp continuous_snd).tendsto (τ₀, 𝓕.pZero N hB v₀)).eventually (center_glueReg v₀).eventually
  filter_upwards [hg, eventually_all.2 fun c => (tendsto_splitPar (𝓕 := 𝓕) (τ₀ := τ₀) v₀ c).eventually (S c).b_eq_zero_iff] with z h a c x
  exact (gluingConst_eq_zero_iff.trans (a c (nodeOf x))).trans (famPar_fst h x)

/-- The constants are small. -/
theorem eventually_rawConst_lt (v₀ : (ZSp δ hB N) 0) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ z in 𝓝 (τ₀, 𝓕.pZero N hB v₀), ∀ c e, ‖rawConst S z c e‖ < ε :=
  eventually_all.2 fun c => (tendsto_splitPar (𝓕 := 𝓕) (τ₀ := τ₀) v₀ c).eventually ((S c).eventually_cst_lt hε)

/-- **Compact sets off the nodal points lie in the part which is used.** -/
theorem eventually_mem_rawDom (v₀ : (ZSp δ hB N) 0) {C : Set (NodedSurface.sigma Y).S} (hC : IsCompact C) (hCn : ∀ q ∈ C, q ∉ (NodedSurface.sigma Y).nodalPts) {R : ℝ} (hR : 0 < R) :
    ∀ᶠ z in 𝓝 (τ₀, 𝓕.pZero N hB v₀), ∀ y ∈ C, y ∈ (rawPairs B (rawConst S z)).dom (rawDiscs S Γf z) R univ := by
  refine hC.eventually_forall_of_forall_eventually (P := fun (z : Λ × (𝓕.PSp N hB) 0) (y : (NodedSurface.sigma Y).S) => y ∈ (rawPairs B (rawConst S z)).dom (rawDiscs S Γf z) R univ) fun y₀ hy₀ => ?_
  have one : ∀ x : Σ c, nodalPts (Y c), ∀ᶠ w : (Λ × (𝓕.PSp N hB) 0) × (NodedSurface.sigma Y).S in 𝓝 ((τ₀, 𝓕.pZero N hB v₀), y₀),
      w.2 ∈ (rawDiscs S Γf w.1).D (.inl x) → ‖rawConst S w.1 x.1 (nodeOf x.2)‖ < R * ‖(rawDiscs S Γf w.1).h (.inl x) w.2‖ := fun x => by
    have hx := RawEnd.pt_mem (B := B) (.inl x)
    by_cases hy : y₀ ∈ (𝓕.𝔅.chart (RawEnd.pt (B := B) (.inl x))).symm '' closedBall 0 1
    · obtain ⟨ζ, hζ, h1⟩ := hy
      have hζt := (𝓕.𝔅.isHolChart hx).2 hζ
      have hs : y₀ ∈ (𝓕.𝔅.chart (RawEnd.pt (B := B) (.inl x))).source := h1 ▸ (𝓕.𝔅.chart _).map_target hζt
      have hv : 𝓕.𝔅.chart (RawEnd.pt (B := B) (.inl x)) y₀ = ζ := by rw [← h1]; exact (𝓕.𝔅.chart _).right_inv hζt
      have hζ0 : ζ ≠ 0 := by
        rintro rfl
        have h2 := (𝓕.𝔅.chart (RawEnd.pt (B := B) (.inl x))).left_inv (𝓕.𝔅.isHolChart hx).1.1
        rw [(𝓕.𝔅.isHolChart hx).1.2.1, h1] at h2
        exact hCn _ hy₀ (h2 ▸ mem_nodalPts_sigma.2 x.2.2)
      have hw₀ : (τ₀, (0 : (𝓕.T.F x.1).𝔡.E)) ∈ OΛ x.1 := by
        have h2 := (S x.1).mem.self_of_nhds.1
        rwa [show (S x.1).v (τ₀, 0) = 0 from ((S x.1).ident.self_of_nhds rfl).2] at h2
      have hne : ((D x.1).Γ x.2).G ((τ₀, 0), ζ) ≠ 0 := fun h => by
        have h3 := (D x.1).left x.2 _ hw₀ ζ
        rw [h, ((D x.1).Γ' x.2).zero _ hw₀] at h3
        exact hζ0 h3.symm
      have k1 : ContinuousAt ((D x.1).Γ x.2).G ((τ₀, 0), ζ) := (((D x.1).Γ x.2).smooth _ hw₀ ζ).continuousAt
      have k2 : Tendsto (fun w : (Λ × (𝓕.PSp N hB) 0) × (NodedSurface.sigma Y).S => (rawPar S w.1 x.1, 𝓕.𝔅.chart (RawEnd.pt (B := B) (.inl x)) w.2)) (𝓝 ((τ₀, 𝓕.pZero N hB v₀), y₀)) (𝓝 ((τ₀, 0), ζ)) := by
        refine ((tendsto_rawPar S v₀ x.1).comp (continuous_fst.tendsto _)).prodMk_nhds ?_
        have := ((𝓕.𝔅.chart (RawEnd.pt (B := B) (.inl x))).continuousAt hs).tendsto.comp (continuous_snd.tendsto ((τ₀, 𝓕.pZero N hB v₀), y₀))
        rwa [hv] at this
      have k3 := (k1.tendsto.comp k2).norm
      have hm : 0 < ‖((D x.1).Γ x.2).G ((τ₀, 0), ζ)‖ / 2 := half_pos (norm_pos_iff.2 hne)
      filter_upwards [k3.eventually (lt_mem_nhds (half_lt_self (norm_pos_iff.2 hne))), (continuous_fst.tendsto ((τ₀, 𝓕.pZero N hB v₀), y₀)).eventually (eventually_rawConst_lt S v₀ (mul_pos hR hm))] with w a1 a2 _
      exact (a2 x.1 _).trans (mul_lt_mul_of_pos_left a1 hR)
    · have hcl := isClosed_disc (𝓕.𝔅.isHolChart hx).2
      filter_upwards [(continuous_snd.tendsto ((τ₀, 𝓕.pZero N hB v₀), y₀)).eventually (hcl.isOpen_compl.mem_nhds hy)] with w a1 a2
      obtain ⟨ζ, hζ, h2⟩ := (mem_discsAt_iff RawEnd.pt_mem).1 a2
      exact (a1 ⟨ζ, mem_closedBall_zero_iff.2 hζ.le, h2⟩).elim
  filter_upwards [eventually_all.2 one] with w a
  exact ⟨mem_univ _, by rintro _ ⟨x, rfl⟩ _ hx; exact a x hx⟩

/-- The changes of coordinates are holomorphic in a disc which does not depend on `w` near `w₀`. -/
theorem DiscFamily.exists_holo {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {O : Set W} {Γ Γ' : DiscFamily W O} (hO : IsOpen O) (hΓ : ∀ w ∈ O, ∀ z, Γ'.G (w, Γ.G (w, z)) = z) {w₀ : W} (hw₀ : w₀ ∈ O) :
    ∃ r₀ > 0, ∀ᶠ w in 𝓝 w₀, ∀ z, ‖Γ.G (w, z)‖ < r₀ → DifferentiableAt ℂ (fun z => Γ.G (w, z)) z := by
  have h1 : Tendsto (fun y : W × ℂ => (y.1, Γ'.G y)) (𝓝 (w₀, 0)) (𝓝 (w₀, 0)) := by
    have := (continuousAt_fst (p := (w₀, (0 : ℂ)))).prodMk (Γ'.smooth w₀ hw₀ 0).continuousAt
    rw [ContinuousAt, Γ'.zero w₀ hw₀] at this
    exact this
  have h2 := h1.eventually (Γ.holo w₀ hw₀)
  rw [nhds_prod_eq] at h2
  obtain ⟨p1, hp1, p2, hp2, h3⟩ := eventually_prod_iff.1 h2
  obtain ⟨r₀, hr₀, h4⟩ := Metric.eventually_nhds_iff.1 hp2
  refine ⟨r₀, hr₀, ?_⟩
  filter_upwards [hp1, hO.mem_nhds hw₀] with w h5 h6 z hz
  have h7 := h3 h5 (h4 (y := Γ.G (w, z)) (by rwa [dist_zero_right]))
  simpa only [hΓ w h6] using h7

/-- **The coordinates in the discs are holomorphic for `j(v')`**, on discs of a radius which does not depend on `z` near the centre. -/
theorem exists_holFun_raw (hOΛ : ∀ c, IsOpen (OΛ c)) (hΓ : ∀ c x, ∀ w ∈ OΛ c, ∀ z, (Γf c x).G (w, (Γf' c x).G (w, z)) = z ∧ (Γf' c x).G (w, (Γf c x).G (w, z)) = z) (v₀ : (ZSp δ hB N) 0) :
    ∃ r₀ > 0, ∀ᶠ z in 𝓝 (τ₀, 𝓕.pZero N hB v₀), ∀ x : RawEnd B, ∀ p ∈ (rawDiscs S Γf z).D x, ‖(rawDiscs S Γf z).h x p‖ < r₀ → HolFun (sigmaACS fun c => (𝓕.S.G c).𝔡.j (rawPar S z c).2) ((rawDiscs S Γf z).h x) p := by
  have hfE : Finite (RawEnd B) := by
    have : Finite (FreePunct B) := (hB.finite_neg.union hB.finite_pos).to_subtype
    infer_instance
  have hw₀ : ∀ c, (τ₀, (0 : (𝓕.T.F c).𝔡.E)) ∈ OΛ c := fun c => by
    have h2 := (S c).mem.self_of_nhds.1
    rwa [show (S c).v (τ₀, 0) = 0 from ((S c).ident.self_of_nhds rfl).2] at h2
  have hV : ∀ᶠ z in 𝓝 (τ₀, 𝓕.pZero N hB v₀), ∀ c, (rawPar S z c).2 ∈ (𝓕.S.G c).𝔡.V := eventually_all.2 fun c => (tendsto_splitPar (𝓕 := 𝓕) (τ₀ := τ₀) v₀ c).eventually ((S c).mem.mono fun _ h => h.2)
  -- the charts are holomorphic for `j(v)`
  have chart : ∀ v : 𝓕.DefPar, (∀ c, v c ∈ (𝓕.S.G c).𝔡.V) → ∀ x : RawEnd B, ∀ ζ : ℂ, ‖ζ‖ < 1 → HolFun (sigmaACS fun c => (𝓕.S.G c).𝔡.j (v c)) (𝓕.𝔅.chart x.pt) ((𝓕.𝔅.chart x.pt).symm ζ) := fun v hv x ζ hζ => by
    have hζ' : ζ ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hζ.le
    have hs := (𝓕.𝔅.chart x.pt).map_target ((𝓕.𝔅.isHolChart x.pt_mem).2 hζ')
    have hd := (𝓕.𝔅.isHolChart x.pt_mem).1.2.2 _ hs
    refine ⟨_, hd.1.hasMFDerivAt, fun u => ?_⟩
    have key : (sigmaACS fun c => (𝓕.S.G c).𝔡.j (v c)).J ((𝓕.𝔅.chart x.pt).symm ζ) = (NodedSurface.sigma Y).j.J ((𝓕.𝔅.chart x.pt).symm ζ) := by
      rcases x with ⟨c, x⟩ | ⟨y, hy⟩
      · have e1 : 𝓕.𝔅.chart (RawEnd.pt (B := B) (.inl ⟨c, x⟩)) = sigmaChart c ((𝓕.S.G c).𝒟.chart x) := chart_rawEnd (hB := hB) x
        rw [e1]
        have hz : ((𝓕.S.G c).𝒟.chart x).symm ζ ∈ (𝓕.T.F c).𝒟.cdisk x 1 := by
          have h1 := (𝓕.S.G c).𝒟.target x hζ'
          exact ⟨((𝓕.S.G c).𝒟.chart x).map_target h1, (congrArg norm (((𝓕.S.G c).𝒟.chart x).right_inv h1)).trans_le hζ.le⟩
        exact (𝓕.T.F c).agrees _ (hv c) x _ hz
      · change (sigmaACS fun c => (𝓕.S.G c).𝔡.j (v c)).J ((𝓕.𝔅.chart y).symm ζ) = (NodedSurface.sigma Y).j.J ((𝓕.𝔅.chart y).symm ζ)
        rw [chart_free hy]
        exact 𝓕.free_agrees y hy _ _ ⟨ζ, hζ', rfl⟩ _ (hv _)
    rw [key]; exact hd.2 u
  have one : ∀ x : RawEnd B, ∃ r₀ > 0, ∀ᶠ z in 𝓝 (τ₀, 𝓕.pZero N hB v₀), ∀ ζ, ‖rawMap Γf D (rawPar S z) x ζ‖ < r₀ → DifferentiableAt ℂ (rawMap Γf D (rawPar S z) x) ζ := by
    rintro (⟨c, x⟩ | y)
    · obtain ⟨r₀, h1, h2⟩ := DiscFamily.exists_holo (hOΛ c) ((D c).left x) (hw₀ c)
      exact ⟨r₀, h1, (tendsto_rawPar S v₀ c).eventually h2⟩
    · obtain ⟨r₀, h1, h2⟩ := DiscFamily.exists_holo (Γ := Γf y.1.1 y.1.2) (Γ' := Γf' y.1.1 y.1.2) (hOΛ y.1.1) (fun w hw z => (hΓ _ _ w hw z).2) (hw₀ y.1.1)
      exact ⟨r₀, h1, (tendsto_rawPar S v₀ y.1.1).eventually h2⟩
  choose r₀ h1 h2 using one
  obtain ⟨ρ, hρ, hρr⟩ : ∃ ρ > 0, ∀ x, ρ ≤ r₀ x := by
    have : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ x, ρ ≤ r₀ x := eventually_all.2 fun x => nhdsWithin_le_nhds ((eventually_lt_nhds (h1 x)).mono fun _ a => a.le)
    obtain ⟨ρ, a, b⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨ρ, b, a⟩
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [hV, eventually_all.2 h2] with z a1 a2 x p hp hr
  obtain ⟨ζ, hζ, rfl⟩ := (mem_discsAt_iff RawEnd.pt_mem).1 hp
  exact (chart _ a1 x ζ hζ).comp (a2 x _ (hr.trans_le (hρr x)))

end SFT
