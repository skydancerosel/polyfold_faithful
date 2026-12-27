import SFT.Perturbation.LevelSmoothPoints

/-!
# The changes of the domain between two charts, on a compact part of the core

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 12 and Section 17; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.19.

Two charts of the space of buildings are related by isomorphisms `φ_b : S_{ã} → S'_{ã'}` of the glued surfaces, which depend on finitely many parameters `b = ((ã, v), ξ)`.  At a parameter without
gluing on the first side the inverses `φ_b⁻¹` are given, on a compact part `K'` of the core of the second surface, by one map `θ(b, x')` into the core of the first surface, smooth in both variables.

* `LiftAt`: `s ∈ S` represents `φ_b⁻¹[x']`.
* **`exists_liftMap`**: the map `θ`, near a parameter `b₀` with all gluing parameters `0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace SFT.Perturbation

open SFT SmallDiskStructure BuildingDisks NodedSurface BuildingFamily

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {I I' : Type} [Fintype I] [Fintype I'] {Y : I → NodalSurface 0} {Y' : I' → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {B' : BuildingData H (NodedSurface.sigma Y')} {N N' : ℕ} {hB : B.IsBuilding 3 (δ.δ 0).δ} {hB' : B'.IsBuilding 3 (δ.δ 0).δ}
  {P F₀ : Set (NodedSurface.sigma Y).S} {P' F₀' : Set (NodedSurface.sigma Y').S}
  {𝓕 : BuildingFamily B P F₀} {𝓕' : BuildingFamily B' P' F₀'} {L : BaseLoops B N} {L' : BaseLoops B' N'} {β β' : ℝ → ℝ} {Θ : RN N → RN N'}
  {p₀ : (𝓕.PSp N hB) 0} {p₀' : (𝓕'.PSp N' hB') 0} {S : StartIso 𝓕 𝓕' L L' β β' Θ p₀ p₀'} (D : MoveData S) {A' : Anchors B'} {ℛ' : RN N' → RN N'}
  (K' : Constraints (E := E) 𝓕'.𝔅 A' L'.emb ℛ') (hP : ↑K'.pts ⊆ P')

/-- The parameters `((ã, v), ξ)` on the piece `c`. -/
def wB (b : ConPar D K') (c : I) : D.WSp c := (b.1 c, D.xiOf K' b.2 c)

/-- The surface `S_{ã}` with the marked points with the coordinates `ξ`. -/
def tauB (b : ConPar D K') (c : I) : DomainPar (𝓕.T.F c).𝒟 (markedPieces B' P' (D.e c)).marks := ptTau (𝓕.T.F c) (D.y c) (wB D K' b c)

/-- The base point: the parameters of `p₀` and the coordinates of the points `x₀`. -/
def bas : ConPar D K' := (𝓕.famPar p₀, D.xi0 K' hP)

/-- **`s` represents `φ_b⁻¹[x']`.** -/
def LiftAt (b : ConPar D K') (x' : (NodedSurface.sigma Y').S) (s : (NodedSurface.sigma Y).S) : Prop :=
  ∃ (c : I) (q : (Y' (D.e c)).S) (y : (Y c).S), x' = ⟨D.e c, q⟩ ∧ s = ⟨c, y⟩ ∧ y ∈ (𝓕.S.G c).𝒟.dom (GluingProfile.exponential.par (tauB D K' b c).1) ∧
    (𝓕.S.G c).𝒟.proj (GluingProfile.exponential.par (tauB D K' b c).1) y = (D.g c).inv (tauB D K' b c) ((𝓕'.S.G (D.e c)).𝒟.proj ((𝓕'.T.F (D.e c)).c .exponential ((D.g c).μ (tauB D K' b c))) q)

variable {D K'}

theorem LiftAt.iff {b : ConPar D K'} {c : I} {q : (Y' (D.e c)).S} {s : (NodedSurface.sigma Y).S} : LiftAt D K' b ⟨D.e c, q⟩ s ↔
    ∃ y : (Y c).S, s = ⟨c, y⟩ ∧ y ∈ (𝓕.S.G c).𝒟.dom (GluingProfile.exponential.par (tauB D K' b c).1) ∧
      (𝓕.S.G c).𝒟.proj (GluingProfile.exponential.par (tauB D K' b c).1) y = (D.g c).inv (tauB D K' b c) ((𝓕'.S.G (D.e c)).𝒟.proj ((𝓕'.T.F (D.e c)).c .exponential ((D.g c).μ (tauB D K' b c))) q) := by
  constructor
  · rintro ⟨c₁, q₁, y, h1, h2, h3, h4⟩
    obtain rfl : c = c₁ := D.e.injective (congrArg Sigma.fst h1)
    obtain rfl : q = q₁ := sigma_mk_injective (β := fun c => (Y' c).S) h1
    exact ⟨y, h2, h3, h4⟩
  · rintro ⟨y, h2, h3, h4⟩; exact ⟨c, q, y, rfl, h2, h3, h4⟩

/-- `s` is off the discs `|z_x| ≤ ρ` of its piece. -/
def OffR (𝓕 : BuildingFamily B P F₀) (ρ : ℝ) (s : (NodedSurface.sigma Y).S) : Prop := ∀ x, s.2 ∉ (𝓕.S.G s.1).𝒟.cdisk x ρ

/-- **Uniqueness** of the representatives off the discs of radius `ρ`, for small gluing constants. -/
theorem LiftAt.unique {ρ : ℝ} (hρ : 0 < ρ) {b : ConPar D K'} (hc : ∀ c x, ‖(GluingProfile.exponential.par (tauB D K' b c).1).at' x‖ < ρ ^ 2) {x' : (NodedSurface.sigma Y').S} {s s' : (NodedSurface.sigma Y).S}
    (h : LiftAt D K' b x' s) (h' : LiftAt D K' b x' s') (ho : OffR 𝓕 ρ s) (ho' : OffR 𝓕 ρ s') : s = s' := by
  obtain ⟨c, q, y, rfl, rfl, h1, h2⟩ := h
  obtain ⟨y', rfl, h1', h2'⟩ := LiftAt.iff.1 h'
  rcases (proj_eq_iff h1 h1').1 (h2.trans h2'.symm) with h3 | ⟨x, h3⟩
  · rw [h3]
  · exfalso
    have a1 : ρ < ‖(𝓕.S.G c).𝒟.chart x y‖ := not_le.1 fun h => ho x ⟨h3.2.1.1, h⟩
    have a2 : ρ < ‖(𝓕.S.G c).𝒟.chart (partner x) y'‖ := not_le.1 fun h => ho' (partner x) ⟨h3.2.2.1.1, h⟩
    have a3 := congrArg norm h3.2.2.2
    rw [norm_mul] at a3
    have a4 := hc c x
    rw [← a3] at a4
    nlinarith

variable [∀ c, Fintype (markedPieces B' P' c).marks]

theorem contDiff_wB (c : I) : ContDiff ℝ ∞ fun b : ConPar D K' => wB D K' b c := contDiff_wOf D K' c

variable (K') in
theorem wB_bas (hO : ∀ c, 𝓕.famPar p₀ c ∈ (𝓕.T.F c).O) (c : I) : wB D K' (bas D K' hP) c = ((𝓕.parO p₀ c).1, ptZero (D.y c)) := D.w_base K' hP hO c

variable (K') in
theorem tendsto_wB (hO : ∀ c, 𝓕.famPar p₀ c ∈ (𝓕.T.F c).O) (c : I) : Tendsto (fun b : ConPar D K' => wB D K' b c) (𝓝 (bas D K' hP)) (𝓝 ((𝓕.parO p₀ c).1, ptZero (D.y c))) := by
  rw [← wB_bas K' hP hO]; exact (contDiff_wB c).continuous.tendsto _

/-- The gluing constants tend to `0`. -/
theorem eventually_small (hO : ∀ c, 𝓕.famPar p₀ c ∈ (𝓕.T.F c).O) (hz : ∀ c x, (𝓕.T.plumb (𝓕.parO p₀) c).at' x = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b in 𝓝 (bas D K' hP), ∀ c x, ‖(GluingProfile.exponential.par (tauB D K' b c).1).at' x‖ < ε := by
  have hf : ∀ c, Finite (nodalPts (Y c)) := fun c => (finite_nodalPts (Y c)).to_subtype
  refine eventually_all.2 fun c => ?_
  have := hf c
  refine eventually_all.2 fun x => ?_
  have h1 := (PtGerm.tendsto_par (F := 𝓕.T.F c) (D.y c) (𝓕.parO p₀ c)).comp (tendsto_wB K' hP hO c)
  have h2 := ((PlumbingPar.continuous_at' x).norm.tendsto _).comp h1
  refine h2.eventually (gt_mem_nhds ?_)
  change ‖(𝓕.T.plumb (𝓕.parO p₀) c).at' x‖ < ε
  rw [hz, norm_zero]; exact hε

/-- **Lifts near one point.** -/
theorem exists_localLift (hO : ∀ c, 𝓕.famPar p₀ c ∈ (𝓕.T.F c).O) {x₀ : (NodedSurface.sigma Y').S} (hx : x₀.2 ∈ (𝓕'.S.G x₀.1).𝒟.dom (𝓕'.T.plumb (𝓕'.parO p₀') x₀.1)) (hn : x₀.2 ∉ nodalPts (Y' x₀.1)) :
    ∃ Φ : ConPar D K' × (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S, Φ (bas D K' hP, x₀) ∉ (NodedSurface.sigma Y).nodalPts ∧
      ∀ᶠ z in 𝓝 (bas D K' hP, x₀), ContMDiffAt (𝓘(ℝ, ConPar D K').prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ Φ z ∧ LiftAt D K' z.1 z.2 (Φ z) := by
  obtain ⟨c, q₀, rfl⟩ := exists_pre D.e x₀
  have hμ : (D.g c).μ (ptTau (𝓕.T.F c) (D.y c) ((𝓕.parO p₀ c).1, ptZero (D.y c))) = 𝓕'.parO p₀' (D.e c) := by
    have h1 := congrFun (D.target_start hP hO) (D.e c)
    exact (congrArg (fun w => (D.g c).μ (ptTau (𝓕.T.F c) (D.y c) w)) (D.w_base K' hP hO c).symm).trans ((D.target_apply (p₀, D.xi0 K' hP) c).symm.trans h1)
  obtain ⟨F, a1, a2, a3⟩ := (D.g c).smoothIsoAt.self_of_nhds.lifts' q₀ (by
    change q₀ ∈ (𝓕'.S.G (D.e c)).𝒟.dom ((𝓕'.T.F (D.e c)).c .exponential ((D.g c).μ (ptTau (𝓕.T.F c) (D.y c) ((𝓕.parO p₀ c).1, ptZero (D.y c)))))
    rw [hμ]; exact hx) hn
  have hb := wB_bas (D := D) K' hP hO c
  have t1 : Tendsto (fun z : ConPar D K' × (NodedSurface.sigma Y').S => (wB D K' z.1 c, pieceRetr Y' (D.e c) z.2)) (𝓝 (bas D K' hP, ⟨D.e c, q₀⟩)) (𝓝 (((𝓕.parO p₀ c).1, ptZero (D.y c)), q₀)) := by
    refine ((tendsto_wB K' hP hO c).comp (continuous_fst.tendsto _)).prodMk_nhds ?_
    have h1 := ((contMDiff_pieceRetr (Y' := Y') (D.e c)).continuous.comp continuous_snd).tendsto ((bas D K' hP, ⟨D.e c, q₀⟩) : ConPar D K' × (NodedSurface.sigma Y').S)
    have h2 : pieceRetr Y' (D.e c) ⟨D.e c, q₀⟩ = q₀ := pieceRetr_mk _ _
    exact Eq.mp (congrArg (fun w => Tendsto _ _ (𝓝 w)) h2) h1
  refine ⟨fun z => ⟨c, F (wB D K' z.1 c, pieceRetr Y' (D.e c) z.2)⟩, fun h => a2 ?_, ?_⟩
  · have h1 := mem_nodalPts_sigma.1 h
    have h2 : (wB D K' (bas D K' hP) c, pieceRetr Y' (D.e c) (⟨D.e c, q₀⟩ : (NodedSurface.sigma Y').S)) = (((𝓕.parO p₀ c).1, ptZero (D.y c)), q₀) := Prod.ext hb (pieceRetr_mk _ _)
    exact Eq.mp (congrArg (· ∈ nodalPts (Y c)) (congrArg F h2)) h1
  · have t2 : ∀ᶠ z : ConPar D K' × (NodedSurface.sigma Y').S in 𝓝 (bas D K' hP, ⟨D.e c, q₀⟩), z.2 ∈ range (pieceMk (Y := Y') (D.e c)) :=
      (continuous_snd.tendsto ((bas D K' hP, ⟨D.e c, q₀⟩) : ConPar D K' × (NodedSurface.sigma Y').S)).eventually ((isOpenEmbedding_pieceMk (Y := Y') (D.e c)).isOpen_range.mem_nhds ⟨q₀, rfl⟩)
    filter_upwards [t1.eventually a1, t1.eventually a3, t2] with z b1 b2 ⟨q, b3⟩
    refine ⟨?_, ?_⟩
    · have h1 : ContMDiffAt (𝓘(ℝ, ConPar D K').prod 𝓘(ℝ, E2)) (𝓘(ℝ, D.WSp c).prod 𝓘(ℝ, E2)) ∞ (fun z : ConPar D K' × (NodedSurface.sigma Y').S => (wB D K' z.1 c, pieceRetr Y' (D.e c) z.2)) z :=
        (ContMDiffAt.comp (I' := 𝓘(ℝ, ConPar D K')) z (contDiff_wB c).contMDiff.contMDiffAt contMDiffAt_fst).prodMk (ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) z (contMDiff_pieceRetr _).contMDiffAt contMDiffAt_snd)
      exact ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (g := fun y : (Y c).S => (⟨c, y⟩ : (NodedSurface.sigma Y).S)) z (contMDiff_sigmaMk' (k := ∞) c).contMDiffAt (ContMDiffAt.comp (g := F) z b1 h1)
    · obtain ⟨b, x⟩ := z
      obtain rfl : (⟨D.e c, q⟩ : (NodedSurface.sigma Y').S) = x := b3
      refine LiftAt.iff.2 ⟨_, rfl, b2.1, b2.2.trans ?_⟩
      exact congrArg (fun q => (D.g c).inv (tauB D K' b c) ((𝓕'.S.G (D.e c)).𝒟.proj ((𝓕'.T.F (D.e c)).c .exponential ((D.g c).μ (tauB D K' b c))) q)) (pieceRetr_mk (Y' := Y') (D.e c) q)

/-- **The inverse isomorphisms on a compact part of the core.** Let all gluing parameters of `p₀` be `0`, and let `C'` be a compact set of points of `S'` which remain in the glued surface of `p₀'` and are
not nodal.  Near the parameter `b₀` of `p₀` there is a map `θ`, smooth in both variables at the points of `C'`, for which `θ(b, x')` represents `φ_b⁻¹[x']`; the points `θ(b, x')` stay in a compact set of points which
are not nodal; and they are unique off small discs at the nodal points. -/
theorem exists_liftMap (hO : ∀ c, 𝓕.famPar p₀ c ∈ (𝓕.T.F c).O) (hz : ∀ c x, (𝓕.T.plumb (𝓕.parO p₀) c).at' x = 0) {C' : Set (NodedSurface.sigma Y').S} (hC' : IsCompact C')
    (hd : ∀ x ∈ C', x.2 ∈ (𝓕'.S.G x.1).𝒟.dom (𝓕'.T.plumb (𝓕'.parO p₀') x.1) ∧ x.2 ∉ nodalPts (Y' x.1)) :
    ∃ θ : ConPar D K' → (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S, (∀ x ∈ C', θ (bas D K' hP) x ∉ (NodedSurface.sigma Y).nodalPts) ∧
      ∀ᶠ b in 𝓝 (bas D K' hP), ∀ x ∈ C', ContMDiffAt (𝓘(ℝ, ConPar D K').prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ (fun z : ConPar D K' × (NodedSurface.sigma Y').S => θ z.1 z.2) (b, x) ∧ LiftAt D K' b x (θ b x) := by
  classical
  let Loc : ℝ → (NodedSurface.sigma Y').S → Prop := fun ρ x₀ => ∃ Φ : ConPar D K' × (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S,
    ∀ᶠ z in 𝓝 (bas D K' hP, x₀), ContMDiffAt (𝓘(ℝ, ConPar D K').prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ Φ z ∧ LiftAt D K' z.1 z.2 (Φ z) ∧ OffR 𝓕 ρ (Φ z)
  have hoff : ∀ {ρ ρ' : ℝ}, ρ' ≤ ρ → ∀ {s}, OffR 𝓕 ρ s → OffR 𝓕 ρ' s := fun h s hs x hx => hs x ⟨hx.1, hx.2.trans h⟩
  have key : ∃ ρ : ℝ, (0 < ρ ∧ ρ ≤ 1) ∧ ∀ x ∈ C', Loc ρ x := by
    refine hC'.induction_on (p := fun T => ∃ ρ : ℝ, (0 < ρ ∧ ρ ≤ 1) ∧ ∀ x ∈ T, Loc ρ x) ⟨1, ⟨one_pos, le_rfl⟩, fun _ h => h.elim⟩ ?_ ?_ ?_
    · rintro s t hst ⟨ρ, h1, h2⟩; exact ⟨ρ, h1, fun x hx => h2 x (hst hx)⟩
    · rintro s t ⟨ρ, h1, h2⟩ ⟨ρ', h1', h2'⟩
      refine ⟨min ρ ρ', ⟨lt_min h1.1 h1'.1, (min_le_left _ _).trans h1.2⟩, ?_⟩
      rintro x (hx | hx)
      · obtain ⟨Φ, h⟩ := h2 x hx; exact ⟨Φ, h.mono fun z a => ⟨a.1, a.2.1, hoff (min_le_left _ _) a.2.2⟩⟩
      · obtain ⟨Φ, h⟩ := h2' x hx; exact ⟨Φ, h.mono fun z a => ⟨a.1, a.2.1, hoff (min_le_right _ _) a.2.2⟩⟩
    · intro x₀ hx₀
      obtain ⟨Φ, a1, a2⟩ := exists_localLift (D := D) (K' := K') hP hO (hd x₀ hx₀).1 (hd x₀ hx₀).2
      have a3 : ∃ ρ : ℝ, (0 < ρ ∧ ρ ≤ 1) ∧ OffR 𝓕 ρ (Φ (bas D K' hP, x₀)) := by
        generalize Φ (bas D K' hP, x₀) = s at a1
        obtain ⟨c, y⟩ := s
        have hy : y ∉ nodalPts (Y c) := fun h => a1 (mem_nodalPts_sigma.2 h)
        have := (finite_nodalPts (Y c)).to_subtype
        have h1 : ∀ x : nodalPts (Y c), ∀ᶠ ρ in 𝓝[>] (0 : ℝ), y ∉ (𝓕.S.G c).𝒟.cdisk x ρ := fun x => by
          by_cases h : y ∈ ((𝓕.S.G c).𝒟.chart x).source
          · have h2 : (𝓕.S.G c).𝒟.chart x y ≠ 0 := fun h0 => hy (by
              have h3 : y = x.1 := ((𝓕.S.G c).𝒟.chart x).injOn h (self_mem_cdisk (𝒟 := (𝓕.S.G c).𝒟) x zero_le_one).1 (h0.trans ((𝓕.S.G c).𝒟.zero x).symm)
              exact h3 ▸ x.2)
            filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds (norm_pos_iff.2 h2))] with ρ hρ hy' using absurd hy'.2 (not_le.2 hρ)
          · exact Eventually.of_forall fun ρ hy' => h hy'.1
        obtain ⟨ρ, h2, h3⟩ := ((eventually_all.2 h1).and (Ioc_mem_nhdsGT (zero_lt_one' ℝ))).exists
        exact ⟨ρ, h3, h2⟩
      obtain ⟨ρ, hρ, a4⟩ := a3
      have a5 : ∀ᶠ z in 𝓝 (bas D K' hP, x₀), OffR 𝓕 ρ (Φ z) := by
        have h1 : IsOpen {s : (NodedSurface.sigma Y).S | OffR 𝓕 ρ s} := isOpen_sigma_iff.2 fun c => by
          have := (finite_nodalPts (Y c)).to_subtype
          have h2 : IsOpen (⋂ x, ((𝓕.S.G c).𝒟.cdisk x ρ)ᶜ) := isOpen_iInter_of_finite fun x => (isClosed_cdisk x hρ.2).isOpen_compl
          have h3 : (pieceMk (Y := Y) c ⁻¹' {s : (NodedSurface.sigma Y).S | OffR 𝓕 ρ s}) = ⋂ x, ((𝓕.S.G c).𝒟.cdisk x ρ)ᶜ := Set.ext fun y => ⟨fun h => mem_iInter.2 h, fun h => mem_iInter.1 h⟩
          exact Eq.mpr (congrArg IsOpen h3) h2
        exact a2.self_of_nhds.1.continuousAt.eventually (h1.mem_nhds a4)
      have a6 := (a2.and a5).eventually_nhds
      have a7 : ∀ᶠ x in 𝓝 x₀, ∀ᶠ z in 𝓝 (bas D K' hP, x), (ContMDiffAt (𝓘(ℝ, ConPar D K').prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ Φ z ∧ LiftAt D K' z.1 z.2 (Φ z)) ∧ OffR 𝓕 ρ (Φ z) :=
        ((Continuous.prodMk_right (bas D K' hP)).tendsto x₀).eventually a6
      exact ⟨_, mem_nhdsWithin_of_mem_nhds a7, ρ, hρ, fun x hx => ⟨Φ, hx.mono fun z h => ⟨h.1.1, h.1.2, h.2⟩⟩⟩
  obtain ⟨ρ, hρ, hloc⟩ := key
  let dflt : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S := fun x => ⟨preC D.e x, (nonempty_piece _).some⟩
  let θ : ConPar D K' → (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S := fun b x => if h : ∃ s, LiftAt D K' b x s ∧ OffR 𝓕 ρ s then h.choose else dflt x
  have huniq : ∀ᶠ b in 𝓝 (bas D K' hP), ∀ x s, LiftAt D K' b x s → OffR 𝓕 ρ s → θ b x = s := by
    filter_upwards [eventually_small (D := D) (K' := K') hP hO hz (ε := ρ ^ 2) (pow_pos hρ.1 2)] with b hb x s h1 h2
    have h : ∃ s, LiftAt D K' b x s ∧ OffR 𝓕 ρ s := ⟨s, h1, h2⟩
    change (if h : ∃ s, LiftAt D K' b x s ∧ OffR 𝓕 ρ s then h.choose else dflt x) = s
    rw [dif_pos h]
    exact LiftAt.unique hρ.1 hb h.choose_spec.1 h1 h.choose_spec.2 h2
  have main : ∀ᶠ b in 𝓝 (bas D K' hP), ∀ x ∈ C', ContMDiffAt (𝓘(ℝ, ConPar D K').prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ (fun z : ConPar D K' × (NodedSurface.sigma Y').S => θ z.1 z.2) (b, x) ∧
      LiftAt D K' b x (θ b x) ∧ OffR 𝓕 ρ (θ b x) := by
    refine hC'.eventually_forall_of_forall_eventually (P := fun b x => ContMDiffAt (𝓘(ℝ, ConPar D K').prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ (fun z : ConPar D K' × (NodedSurface.sigma Y').S => θ z.1 z.2) (b, x) ∧
      LiftAt D K' b x (θ b x) ∧ OffR 𝓕 ρ (θ b x)) fun x₀ hx₀ => ?_
    obtain ⟨Φ, h⟩ := hloc x₀ hx₀
    have h2 : ∀ᶠ z in 𝓝 (bas D K' hP, x₀), θ z.1 z.2 = Φ z := by
      filter_upwards [h, (continuous_fst.tendsto (bas D K' hP, x₀)).eventually huniq] with z a1 a2 using a2 _ _ a1.2.1 a1.2.2
    filter_upwards [h, h2.eventually_nhds] with z a1 a2
    have a3 : θ z.1 z.2 = Φ z := a2.self_of_nhds
    exact ⟨a1.1.congr_of_eventuallyEq a2, by rw [a3]; exact a1.2.1, by rw [a3]; exact a1.2.2⟩
  refine ⟨θ, fun x hx hn => ?_, main.mono fun b hb x hx => ⟨(hb x hx).1, (hb x hx).2.1⟩⟩
  exact (main.self_of_nhds x hx).2.2 ⟨_, mem_nodalPts_sigma.1 hn⟩ (self_mem_cdisk _ hρ.1.le)

end SFT.Perturbation
