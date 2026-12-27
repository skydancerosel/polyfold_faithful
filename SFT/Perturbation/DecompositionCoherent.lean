import SFT.Perturbation.DecompositionPieces
import SFT.Perturbation.VisibleLimitsFinal

/-!
# Coherent decompositions near a building

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 13–16 and Section 17; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179.

Let `X` be a chart, `b ∈ K` the pieces of its centre, `X_b` charts at the pieces, and `d_b` fields of discs near the pieces.  The buildings `Ψ(p)`, `p` near the centre, are glued from buildings `β_b` near `b`
with the discs `d_b(β_b)` of the `β_b` themselves.  Given the decompositions for discs with free parameters `τ` (`HasPieceMaps`), the parameters `τ(p)` are the solution of `τ_b = λ_b(β^τ_b(p))`.

* `PieceMaps.exists_solution`: the solution, and its uniqueness for `τ` in a neighbourhood which does not depend on `L`.
* **`exists_coherentDecomposition`**: the maps `p ↦ κ_{L, b}(p)` into the charts `X_b`: exact decompositions with normalized coordinates, sc-smoothness, and invariance of the local form of functions:
  with `χ` also `χ ∘ κ_{L, b}` is of level form.
* `exists_nhds_decomposition`: the first statement for the classes of buildings in an open set of the orbit space.
* **`nearDecomposition_of_hasPieceMaps`**: `NearDecomposition` (existence) for the pieces of a building.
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

/-! ## 1. The solution -/

section Solution

variable {ρ : EndStraightening H} {X : ChartData δ} {K : Type} [Fintype K] {A : K → CenterFam δ} {Λ : K → Type} [∀ b, NormedAddCommGroup (Λ b)] [∀ b, NormedSpace ℝ (Λ b)] [∀ b, FiniteDimensional ℝ (Λ b)]
  {G : ∀ b, (NodedSurface.sigma (A b).Y).S → (∀ b, Λ b) × ℂ → ℂ} {τ₀ : ∀ b, Λ b}

theorem isFam_pairs (X : ChartData δ) {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] (τ₀ : Λ) {K' : Set (NodedSurface.sigma X.Y).S} (hK : Core X K') :
    IsFam K' 1 (fun q : Λ × X.Sp 0 => (X.𝓕.famPar q.2, q.1)) (fun q => uOf q.2) (τ₀, X.center) := by
  have h0 : IsFam K' 1 (fun p : X.Sp 0 => X.𝓕.famPar p) (fun p => uOf p) (Prod.snd (τ₀, X.center)) := Change.isFam_uOf X hK X.center_mem
  have h2 : ContDiffAt ℝ 1 (Prod.snd : Λ × X.Sp 0 → X.Sp 0) (τ₀, X.center) := contDiffAt_snd
  have h1 := IsFam.comp (P' := Λ × X.Sp 0) h0 h2
  exact h1.withPar (h1.par.prodMk contDiffAt_fst)

/-- **The parameters of the coherent discs.**  Let `λ_b = l_b((ã, v), ũ)` be functions on the families `A_b` with `LevelSmoothOn`.  There is a function `τ = lam((ã, v), ũ)` of the parameters of `X`, with
`LevelSmoothOn`, such that `l_b(Q_{L, b}(τ(p), p)) = τ(p)_b` for large `L` and `p` near the centre; and `τ(p)` is the only solution in a neighbourhood of `τ₀` which does not depend on `L`. -/
theorem PieceMaps.exists_solution (M : PieceMaps ρ X A G τ₀) {K₁ : ∀ b, Set (NodedSurface.sigma (A b).Y).S} (hK : ∀ b, (A b).Core (K₁ b)) {𝒰 : ∀ b, Set ((A b).Par × (A b).CoreMap)}
    {l : ∀ b, (A b).Par → (A b).CoreMap → Λ b} (hl : ∀ b, LevelSmoothOn (K₁ b) (𝒰 b) (l b)) (hm : ∀ b, ((A b).𝓕.famPar (A b).center, (A b).uOf (A b).center) ∈ 𝒰 b)
    (h₀ : ∀ b, l b ((A b).𝓕.famPar (A b).center) ((A b).uOf (A b).center) = τ₀ b) :
    ∃ (K' : Set (NodedSurface.sigma X.Y).S) (𝒱 : Set (ParOf X × CoreMap X)) (lam : ParOf X → CoreMap X → ∀ b, Λ b) (C : Set (∀ b, Λ b)), Core X K' ∧ LevelSmoothOn K' 𝒱 lam ∧
      (X.𝓕.famPar X.center, uOf X.center) ∈ 𝒱 ∧ lam (X.𝓕.famPar X.center) (uOf X.center) = τ₀ ∧ C ∈ 𝓝 τ₀ ∧
      ∀ᶠ L in atTop, ∀ᶠ p in 𝓝 X.center, p ∈ X.O →
        (∀ b, l b ((A b).𝓕.famPar (M.Q L b (lam (X.𝓕.famPar p) (uOf p), p))) ((A b).uOf (M.Q L b (lam (X.𝓕.famPar p) (uOf p), p))) = lam (X.𝓕.famPar p) (uOf p) b) ∧
        ∀ τ ∈ C, (∀ b, l b ((A b).𝓕.famPar (M.Q L b (τ, p))) ((A b).uOf (M.Q L b (τ, p))) = τ b) → τ = lam (X.𝓕.famPar p) (uOf p) := by
  choose K₀ 𝒲 P a1 a2 a3 a4 C₀ a5 a6 using fun b => M.core b (K₁ b) (hK b)
  have hK' : Core X (⋃ b, K₀ b) := ⟨isCompact_iUnion fun b => (a1 b).1, fun x hx => let ⟨b, hb⟩ := mem_iUnion.1 hx; (a1 b).2 x hb⟩
  have b1 : ∀ b, LevelMap (⋃ b, K₀ b) (K₁ b) (𝒲 b) (P b) := fun b => (a2 b).superset (subset_iUnion K₀ b)
  -- at the centre
  have b2 : ∀ b, ∀ᶠ τ in 𝓝 τ₀, P b (X.𝓕.famPar X.center, τ) (uOf X.center) ∈ 𝒰 b ∧ l b (P b (X.𝓕.famPar X.center, τ) (uOf X.center)).1 (P b (X.𝓕.famPar X.center, τ) (uOf X.center)).2 = τ₀ b :=
    fun b => (a4 b).mono fun τ h => by
      have e : ((A b).𝓕.famPar (A b).center, (P b (X.𝓕.famPar X.center, τ) (uOf X.center)).2) = P b (X.𝓕.famPar X.center, τ) (uOf X.center) := Prod.ext h.1.symm rfl
      refine ⟨e ▸ (hl b).dom.congr (hm b) h.2.symm, ?_⟩
      rw [h.1, ← (hl b).eq_of_eqOn (hm b) h.2.symm]; exact h₀ b
  have hf := isFam_pairs X τ₀ hK'
  have b3 : ∀ x ∈ ⋃ b, K₀ b, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × RN X.N) 1 (uOf X.center) x := fun x hx =>
    ContMDiffAt.comp (I' := 𝓘(ℝ, (∀ b, Λ b) × X.Sp 0).prod 𝓘(ℝ, E2)) (g := fun q : ((∀ b, Λ b) × X.Sp 0) × (NodedSurface.sigma X.Y).S => uOf q.1.2 q.2) (f := fun x => ((τ₀, X.center), x)) x
      (hf.map x hx) (contMDiffAt_const.prodMk contMDiffAt_id)
  obtain ⟨𝒱, lam, C, c1, c2, c3, c4, c5⟩ := exists_levelSmooth_solution b1 b3 hl (fun b => ⟨a3 b, (b2 b).self_of_nhds.1⟩) fun b => (b2 b).mono fun _ h => h.2
  -- the pieces are in the domains
  have d1 : ∀ᶠ q : (∀ b, Λ b) × X.Sp 0 in 𝓝 (τ₀, X.center), ∀ b, P b (X.𝓕.famPar q.2, q.1) (uOf q.2) ∈ 𝒰 b :=
    eventually_all.2 fun b => (((b1 b).comp (hl b)).dom.isOpen hf ⟨a3 b, (b2 b).self_of_nhds.1⟩).mono fun _ h => h.2
  rw [nhds_prod_eq] at d1
  obtain ⟨C₁, d2, N₁, d3, d4⟩ := eventually_prod_iff.1 d1
  have d5 : Tendsto (fun p => lam (X.𝓕.famPar p) (uOf p)) (𝓝 X.center) (𝓝 τ₀) := by
    have := (c2.contDiffAt le_rfl (Change.isFam_uOf X hK' X.center_mem) c3).continuousAt.tendsto
    rw [c4] at this; exact this
  refine ⟨_, 𝒱, lam, C ∩ ({τ | C₁ τ} ∩ ⋂ b, C₀ b), hK', c2, c3, c4, inter_mem c1 (inter_mem d2 (iInter_mem.2 a5)), ?_⟩
  filter_upwards [eventually_all.2 a6] with L e1
  filter_upwards [eventually_all.2 e1, d3, X.toFam.eventually_mem hK' c2.dom c3, d5.eventually d2, d5.eventually (iInter_mem.2 a5)] with p f1 f2 f3 f4 f5 hp
  have key : ∀ τ, C₁ τ → τ ∈ ⋂ b, C₀ b → ∀ b, l b ((A b).𝓕.famPar (M.Q L b (τ, p))) ((A b).uOf (M.Q L b (τ, p))) = l b (P b (X.𝓕.famPar p, τ) (uOf p)).1 (P b (X.𝓕.famPar p, τ) (uOf p)).2 := fun τ h1 h2 b => by
    obtain ⟨g1, g2⟩ := f1 b hp τ (mem_iInter.1 h2 b)
    rw [g1]; exact ((hl b).eq_of_eqOn (d4 h1 f2 b) g2).symm
  obtain ⟨g1, g2⟩ := c5 _ _ f3
  exact ⟨fun b => (key _ f4 f5 b).trans (g1 b).2.2, fun τ hτ h => g2 τ hτ.1 fun b => (key τ hτ.2.1 hτ.2.2 b).symm.trans (h b)⟩

end Solution

/-! ## 2. The maps into the charts of the pieces -/

/-- A coordinate which corresponds to one of the class of `d` under an isomorphism is of the class of `d`. -/
theorem mk_of_pullDiscs {V : Set (Building H 3 (δ.δ 0).δ)} {d : DiscFam δ} (hd : Natural V d) {α β : Building H 3 (δ.δ 0).δ} (hα : α ∈ V) (Ψ : Building.Iso α β) {x : α.dom.S} (hx : x ∈ α.data.neg ∪ α.data.pos)
    {N : ∀ x : β.dom.S, Set (CoordAt β.dom x)} (hN : ∀ h' ∈ N (Ψ.φ.φ x), d β (Ψ.φ.φ x) = DiscAt.mk h') {h : CoordAt α.dom x} (hh : h ∈ pullDiscs Ψ N x) : d α x = DiscAt.mk h := by
  obtain ⟨h', h1, h2⟩ := hh
  rw [← hd α β Ψ hα x hx, hN h' h1, DiscAt.pull_mk]
  exact DiscAt.mk_eq.2 ⟨1, one_ne_zero, h2.mono fun y hy => by change h'.1 (Ψ.φ.φ y) = 1 * h.1 y; rw [one_mul, hy]⟩

attribute [local instance] marksFintype CenterFam.freeFintype

set_option maxHeartbeats 1600000 in
/-- **Coherent decompositions.**  Let the families `A_b` with centres `b` have pieces of the buildings near the centre of `X` as members, for all coordinates (`HasPieceMaps`), let `X_b` be charts at the `b`,
and `d_b` fields of discs near the `b`.  For all large `σ` there are maps `κ_{L, b}` into the charts `X_b` with the following properties.

* For all neighbourhoods `U_b` of the centres and all large `L` there is an open invariant neighbourhood `N` of the centre of `X`, such that for `p ∈ N` the building `Ψ(p)` is glued from buildings `β_b`,
  isomorphic to the members `κ_{L, b}(p) ∈ U_b` of `X_b`, with the discs `d_b(β_b)`, by an exact decomposition with normalized coordinates of the scale `σ`; and the `κ_{L, b}` are sc-smooth on `N ∩ {r ≥ 0}`.
* If `χ` is of level form at the centre of `X_b`, then `χ(κ_{L, b}(p))` is for large `L` and `p` near the centre a function `F((ã, v), ũ)` with `LevelSmoothOn`, which does not depend on `L`. -/
theorem exists_coherentDecomposition [CompactSpace Q] (ρ : EndStraightening H) (X : ChartData δ) {K : Type} [Fintype K] (A : K → CenterFam δ) (Xb : K → ChartData δ)
    (Φ : ∀ b, Building.Iso ((A b).glued (A b).center (A b).center_mem) ((Xb b).glued (Xb b).center (Xb b).center_mem)) {V : K → Set (Building H 3 (δ.δ 0).δ)} {d : K → DiscFam δ}
    (hd : ∀ b, IsDiscField (V b) (d b)) (hV : ∀ b, (Xb b).glued (Xb b).center (Xb b).center_mem ∈ V b) (hM : HasPieceMaps ρ X A) :
    ∀ᶠ σ : ℝ in atTop, ∃ κ : ℝ → ∀ b, X.Sp 0 → (Xb b).Sp 0,
      (∀ U : ∀ b, Set ((Xb b).Sp 0), (∀ b, U b ∈ 𝓝 (Xb b).center) → ∀ᶠ L in atTop, ∃ N : Set (X.Sp 0), IsOpen N ∧ X.center ∈ N ∧ (∀ f : X.Aut, ∀ p ∈ N, act f p ∈ N) ∧
        (∀ p ∈ N, ∀ hp : p ∈ X.O, ∃ (hq : ∀ b, κ L b p ∈ (Xb b).O) (β : K → Building H 3 (δ.δ 0).δ) (Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (κ L b p) (hq b))), (∀ b, κ L b p ∈ U b) ∧
          ∃ D : Decomposition ρ L d β (X.glued p hp), D.IsExact fun b => pullDiscs (Ψ b) (normDiscs (Xb b) (d b) σ (κ L b p) (hq b))) ∧
        ∀ b, IsScSmooth (E := X.Sp) (F := (Xb b).Sp) (N ∩ {p | ∀ m, 0 ≤ p.1.1 m}) (κ L b)) ∧
      ∀ (b : K) {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (χ : Building H 3 (δ.δ 0).δ → W), HasLevelForm (Xb b) (Xb b).center χ →
        ∃ (K₀ : Set (NodedSurface.sigma X.Y).S) (𝒰 : Set (ParOf X × CoreMap X)) (F : ParOf X → CoreMap X → W), Core X K₀ ∧ LevelSmoothOn K₀ 𝒰 F ∧ (X.𝓕.famPar X.center, uOf X.center) ∈ 𝒰 ∧
          ∀ᶠ L in atTop, ∀ᶠ p in 𝓝 X.center, p ∈ X.O → ∃ hq : κ L b p ∈ (Xb b).O, χ ((Xb b).glued (κ L b p) hq) = F (X.𝓕.famPar p) (uOf p) := by
  let C : ∀ b, FamChange (A b) (Xb b) (Xb b).center_mem (Φ b) := fun b => (FamChange.nonempty _ (Φ b)).some
  choose m K₁ 𝒰 l G a1 a2 a3 a4 a5 using fun b => (C b).exists_normForm (d := d b) fun z' hz' => (hd b).form (Xb b) (hV b) z' hz'
  let τ₀ : ∀ b, ∀ i, Fin (m b i) → ℝ := fun b => l b ((A b).𝓕.famPar (A b).center) ((A b).uOf (A b).center)
  let G' : ∀ b, (NodedSurface.sigma (A b).Y).S → (∀ b, ∀ i, Fin (m b i) → ℝ) × ℂ → ℂ := fun b z q => G b z (q.1 b, q.2)
  have hG' : ∀ b, ∀ z ∈ (A b).B.neg ∪ (A b).B.pos, IsHolFam (G' b z) τ₀ := fun b z hz =>
    (a4 b z hz).comp_par (π := fun w : ∀ b, ∀ i, Fin (m b i) → ℝ => w b) rfl (Eventually.of_forall fun w => ((contDiff_pi.1 contDiff_id) b).contDiffAt)
  filter_upwards [hM _ G' τ₀ hG'] with σ hσ
  obtain ⟨M⟩ := hσ
  obtain ⟨K', 𝒱, lam, Cτ, b1, b2, b3, b4, -, b5⟩ := M.exists_solution a1 a2 a3 fun _ => rfl
  let q : X.Sp 0 → (∀ b, ∀ i, Fin (m b i) → ℝ) × X.Sp 0 := fun p => (lam (X.𝓕.famPar p) (uOf p), p)
  have hq₀ : Tendsto q (𝓝 X.center) (𝓝 (τ₀, X.center)) := by
    have := (b2.contDiffAt le_rfl (Change.isFam_uOf X b1 X.center_mem) b3).continuousAt.tendsto
    rw [b4] at this; exact this.prodMk_nhds tendsto_id
  have b3' := X.toFam.eventually_mem b1 b2.dom b3
  -- the transitions at the pieces
  have t1 : ∀ b, ∀ᶠ x in 𝓝 (A b).center, ∀ hx : x ∈ (A b).O, ∃ (hq : (C b).f x ∈ (Xb b).O) (Ψ : Building.Iso ((A b).glued x hx) ((Xb b).glued ((C b).f x) hq)), (C b).Over hx hq Ψ := fun b =>
    (C b).eventually_iso.mono fun x h hx => (h hx).2.2
  have t2 : ∀ b, ∀ᶠ x in 𝓝 (A b).center, x ∈ (A b).O → ∀ hq : (C b).f x ∈ (Xb b).O, (Xb b).glued ((C b).f x) hq ∈ V b := fun b =>
    eventually_nhdsWithin_iff.1 ((C b).tendsto_f.eventually ((hd b).near (Xb b) (hV b)))
  refine ⟨fun L b p => (C b).f (M.Q L b (q p)), fun U hU => ?_, fun b W _ _ χ hχ => ?_⟩
  · have t3 : ∀ b, ∀ᶠ x in 𝓝 (A b).center, x ∈ (A b).O → (C b).f x ∈ U b := fun b => eventually_nhdsWithin_iff.1 ((C b).tendsto_f.eventually (hU b))
    filter_upwards [b5, M.smooth, M.decomposition, eventually_all.2 fun b => M.near b _ ((t1 b).and ((t2 b).and ((t3 b).and ((a5 b).and ((C b).tr.isOpen.mem_nhds (C b).tr.mem)))))] with L c1 c2 c3 c4
    obtain ⟨W, w1, w2, w3⟩ := c2
    obtain ⟨N, n1, n2, n3, n4⟩ := X.𝓕.exists_invariant_nhds X.h₀ X.hP (c1.and ((hq₀.eventually c3).and ((hq₀.eventually (eventually_all.2 c4)).and ((hq₀.eventually (w1.mem_nhds w2)).and (b3'.and
      (((isOpen_glueOpen X.hB).preimage continuous_fst).mem_nhds X.toFam.center_dom.1))))))
    refine ⟨N, n2, n3, fun f p hp => n4 f p hp, fun p hpN hp => ?_, fun b => ?_⟩
    · obtain ⟨e1, e2, e3, -⟩ := n1 hpN
      obtain ⟨e1, -⟩ := e1 hp
      obtain ⟨hQ, e2⟩ := e2 hp
      choose hq Ψ hΨ using fun b => (e3 b).1 (hQ b)
      have hsub : ∀ b, ∀ z ∈ (A b).B.neg ∪ (A b).B.pos, (A b).readDiscs (fun z q => G' b z q + σ) (q p).1 (M.Q L b (q p)) ((A b).pr (M.Q L b (q p)) z) ⊆ pullDiscs (Ψ b) (normDiscs (Xb b) (d b) σ _ (hq b)) ((A b).pr (M.Q L b (q p)) z) :=
        fun b z hz => by
          have := (e3 b).2.2.2.1 (hQ b) (hq b) (Ψ b) (hΨ b) σ z hz
          rw [e1 b] at this; exact this
      have hin : ∀ b, (A b).glued (M.Q L b (q p)) (hQ b) ∈ V b := fun b => (hd b).invariant _ _ ⟨(Ψ b).symm⟩ ((e3 b).2.1 (hQ b) (hq b))
      obtain ⟨D, hD⟩ := e2 d fun b z hz h hh => mk_of_pullDiscs (hd b).natural (hin b) (Ψ b) (by rw [CenterFam.free_glued]; exact mem_image_of_mem _ hz) (fun h' hh' => hh'.1) (hsub b z hz hh)
      refine ⟨hq, _, Ψ, fun b => (e3 b).2.2.1 (hQ b), D, hD.mono fun b x hx => ?_⟩
      rw [CenterFam.free_glued] at hx
      obtain ⟨z, hz, rfl⟩ := hx
      exact hsub b z hz
    · have hN : IsScDomain X.Sp (N ∩ {p | ∀ m, 0 ≤ p.1.1 m}) := X.isScDomain_quad n2
      have s1 : IsScSmooth (E := X.Sp) (F := ScBanach.const (∀ b, ∀ i, Fin (m b i) → ℝ)) (N ∩ {p | ∀ m, 0 ≤ p.1.1 m}) fun p => lam (X.𝓕.famPar p) (uOf p) :=
        isScSmoothOn_chart X.𝓕 X.L b1.2 b2 hN (fun p hp => (n1 hp.1).2.2.2.2.2) fun p hp => (n1 hp.1).2.2.2.2.1
      have s2 : IsScSmooth (E := X.Sp) (F := (ScBanach.const (∀ b, ∀ i, Fin (m b i) → ℝ)).prod X.Sp) (N ∩ {p | ∀ m, 0 ≤ p.1.1 m}) q := IsScSmooth.scPair hN s1 (isScSmooth_id hN)
      have s3 := IsScSmooth.comp hN (isScDomain_pairs X w1) (w3 b).1 s2 fun p hp => ⟨(n1 hp.1).2.2.2.1, hp.2⟩
      exact IsScSmooth.comp hN ((A b).𝓕.isScDomain_inter (C b).tr.isOpen) (C b).tr.smooth s3 fun p hp => ⟨((n1 hp.1).2.2.1 b).2.2.2.2, (w3 b).2 (q p) (n1 hp.1).2.2.2.1 hp.2⟩
  · obtain ⟨K₂, 𝒰₂, F₂, d1, d2, d3, d4, d5⟩ := hχ
    obtain ⟨K₃, 𝒰₃, F₃, e1, e2, e3⟩ := (C b).exists_pull d1 d2 d3 d4
    obtain ⟨K₀, 𝒲, P, f1, f2, f3, f4, C₀, f5, f6⟩ := M.core b K₃ e1
    have g1 := (f2.superset (subset_union_left (t := K'))).comp e2
    have g2 := g1.subst (b2.superset (subset_union_right (s := K₀)))
    have hm₃ := (e3.self_of_nhds (A b).center_mem).1
    have g3 : P (X.𝓕.famPar X.center, τ₀) (uOf X.center) ∈ 𝒰₃ := by
      obtain ⟨h1, h2⟩ := f4.self_of_nhds
      have e : ((A b).𝓕.famPar (A b).center, (P (X.𝓕.famPar X.center, τ₀) (uOf X.center)).2) = P (X.𝓕.famPar X.center, τ₀) (uOf X.center) := Prod.ext h1.symm rfl
      exact e ▸ e2.dom.congr hm₃ h2.symm
    have g4 : (X.𝓕.famPar X.center, uOf X.center) ∈ {y : ParOf X × CoreMap X | y ∈ 𝒱 ∧ ((y.1, lam y.1 y.2), y.2) ∈ {y | y ∈ 𝒲 ∧ P y.1 y.2 ∈ 𝒰₃}} := ⟨b3, by
      change ((X.𝓕.famPar X.center, lam (X.𝓕.famPar X.center) (uOf X.center)), uOf X.center) ∈ _
      rw [b4]; exact ⟨f3, g3⟩⟩
    have g5 : Core X (K₀ ∪ K') := ⟨f1.1.union b1.1, fun x hx => hx.elim (f1.2 x) (b1.2 x)⟩
    refine ⟨_, _, _, g5, g2, g4, ?_⟩
    have h5 : ∀ᶠ x in 𝓝 (A b).center, x ∈ (A b).O → ∀ hq : (C b).f x ∈ (Xb b).O, χ ((Xb b).glued ((C b).f x) hq) = F₂ ((Xb b).𝓕.famPar ((C b).f x)) (uOf ((C b).f x)) :=
      eventually_nhdsWithin_iff.1 ((C b).tendsto_f.eventually d5)
    filter_upwards [f6, M.decomposition, M.near b _ ((t1 b).and (h5.and e3))] with L i1 i2 i3
    filter_upwards [i1, hq₀.eventually i2, hq₀.eventually i3, (continuous_fst.tendsto _).comp hq₀ |>.eventually f5, X.toFam.eventually_mem g5 g2.dom g4] with p j1 j2 j3 j4 j5 hp
    obtain ⟨hQ, -⟩ := j2 hp
    obtain ⟨hq, -⟩ := j3.1 (hQ b)
    refine ⟨hq, ?_⟩
    obtain ⟨k1, k2⟩ := j1 hp _ j4
    rw [j3.2.1 (hQ b) hq, (j3.2.2 (hQ b)).2.2]
    change F₃ ((A b).𝓕.famPar (M.Q L b (q p))) ((A b).uOf (M.Q L b (q p))) = F₃ (P (X.𝓕.famPar p, lam (X.𝓕.famPar p) (uOf p)) (uOf p)).1 (P (X.𝓕.famPar p, lam (X.𝓕.famPar p) (uOf p)) (uOf p)).2
    rw [show (A b).𝓕.famPar (M.Q L b (q p)) = _ from k1]
    exact (e2.eq_of_eqOn j5.2.2 k2).symm

/-- **Coherent decompositions near a point of the orbit space.**  `W` is an open set of classes of buildings; every class in `W` has a representative which is glued from buildings `β_b`, isomorphic to members of
the charts `X_b` with parameters in `U_b`, by an exact decomposition with normalized coordinates of `d_b`.  The order of the choices is: `σ`, `U_b`, then `L`, then `W`. -/
theorem exists_nhds_decomposition [CompactSpace Q] (ρ : EndStraightening H) (X : ChartData δ) (hX : X.IsFull) {K : Type} [Fintype K] (A : K → CenterFam δ) (Xb : K → ChartData δ)
    (Φ : ∀ b, Building.Iso ((A b).glued (A b).center (A b).center_mem) ((Xb b).glued (Xb b).center (Xb b).center_mem)) {V : K → Set (Building H 3 (δ.δ 0).δ)} {d : K → DiscFam δ}
    (hd : ∀ b, IsDiscField (V b) (d b)) (hV : ∀ b, (Xb b).glued (Xb b).center (Xb b).center_mem ∈ V b) (hM : HasPieceMaps ρ X A) :
    ∀ᶠ σ : ℝ in atTop, ∀ U : ∀ b, Set ((Xb b).Sp 0), (∀ b, U b ∈ 𝓝 (Xb b).center) → ∀ᶠ L in atTop, ∃ W : Set (buildingsData δ).gct.toGroupoidStr.OrbitSpace, IsOpen W ∧
      buildingClass δ (X.glued X.center X.center_mem) ∈ W ∧ ∀ α : Building H 3 (δ.δ 0).δ, buildingClass δ α ∈ W → ∃ α' : Building H 3 (δ.δ 0).δ, Nonempty (Building.Iso α α') ∧
        ∃ (q : ∀ b, (Xb b).Sp 0) (hq : ∀ b, q b ∈ (Xb b).O) (β : K → Building H 3 (δ.δ 0).δ) (Ψ : ∀ b, Building.Iso (β b) ((Xb b).glued (q b) (hq b))), (∀ b, q b ∈ U b) ∧
          ∃ D : Decomposition ρ L d β α', D.IsExact fun b => pullDiscs (Ψ b) (normDiscs (Xb b) (d b) σ (q b) (hq b)) := by
  filter_upwards [exists_coherentDecomposition ρ X A Xb Φ hd hV hM] with σ hσ U hU
  obtain ⟨κ, h, -⟩ := hσ
  filter_upwards [h U hU] with L hL
  obtain ⟨N, n1, n2, -, n4, -⟩ := hL
  obtain ⟨r, r1, r2⟩ := Metric.isOpen_iff.1 n1 _ n2
  obtain ⟨W, w1, w2, w3⟩ := exists_nhds_ball hX r1
  refine ⟨W, w1, w2, fun α hα => ?_⟩
  obtain ⟨p, hp, h1, h2⟩ := w3 α hα
  obtain ⟨hq, β, Ψ, h3, h4⟩ := n4 p (r2 h1) hp
  exact ⟨_, h2, _, hq, β, Ψ, h3, h4⟩

/-- **The existence part of `NearDecomposition`** for the pieces of a building `p`: if for full charts `X_b` at the pieces the families `A_b` give the decompositions for discs with free parameters, then the
buildings near `p` have exact decompositions with the discs `d_b`. -/
theorem nearDecomposition_of_hasPieceMaps [CompactSpace Q] (ρ : EndStraightening H) (X : ChartData δ) (hX : X.IsFull) {p : Building H 3 (δ.δ 0).δ} (e : Nonempty (Building.Iso p (X.glued X.center X.center_mem)))
    (A : p.floorPieces → CenterFam δ) (hA : ∀ b, Nonempty (Building.Iso (p.piece b) ((A b).glued (A b).center (A b).center_mem))) {V : p.floorPieces → Set (Building H 3 (δ.δ 0).δ)} {d : p.floorPieces → DiscFam δ}
    (hd : ∀ b, IsDiscField (V b) (d b)) (hV : ∀ b, p.piece b ∈ V b) (hM : HasPieceMaps ρ X A) : NearDecomposition ρ p d fun _ => True := by
  intro Xb hXb
  have h1 : ∀ b, Nonempty (Building.Iso ((A b).glued (A b).center (A b).center_mem) ((Xb b).glued (Xb b).center (Xb b).center_mem)) := fun b => ⟨(hA b).some.symm.trans (hXb b).2.some⟩
  filter_upwards [exists_nhds_decomposition ρ X hX A Xb (fun b => (h1 b).some) hd (fun b => (hd b).invariant _ _ (hXb b).2 (hV b)) hM] with σ hσ U hU
  filter_upwards [hσ U hU] with L hL
  obtain ⟨W, w1, w2, w3⟩ := hL
  refine ⟨W, w1, ?_, fun γ hγ => ?_⟩
  · rw [show buildingClass δ p = buildingClass δ (X.glued X.center X.center_mem) from (buildingClass_eq_iff none).2 e]; exact w2
  · obtain ⟨α, h2, q, hq, β, Ψ, h3, D, h4⟩ := w3 γ hγ
    exact ⟨α, q, hq, β, Ψ, h2, h3, D, h4, trivial⟩

end SFT.Perturbation
