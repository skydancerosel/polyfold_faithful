import SFT.Building.StraightenPieceChoice
import SFT.Perturbation.DecompositionFamily

/-!
# The map of a piece as a composition

Source: Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8, 12 and 13, and Section 17.

* **`exists_pieceTheta`**: on a compact part `K₁` of the core of a piece the maps `u_z ∘ e`, `z = (τ, p)`, are the glued map of `p` at the points `θ(b, y)`, where `b = ((a, v), τ)` are finitely many parameters and `θ` is smooth in `(b, y)`; `θ(b, y) = e(y)` for `a = 0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff glLength glTwist)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface BuildingFamily EndSystem

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {I : Type} [Fintype I] {Y : I → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {δ : WeightSequence J} {hB : B.IsBuilding 3 (δ.δ 0).δ} {P F₀ : Set (NodedSurface.sigma Y).S}
  {𝓕 : BuildingFamily B P F₀} {L : BaseLoops B N} {β : ℝ → ℝ} {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {OΛ : ∀ c, Set (Λ × (𝓕.T.F c).𝔡.E)}
  {D : ∀ c, NodalDiscs (Y c) (Λ × (𝓕.T.F c).𝔡.E) (OΛ c)} {τ₀ : Λ}

/-- A compact part of the core is off small discs at the nodal points. -/
theorem exists_core_radius (𝓕 : BuildingFamily B P F₀) {K : Set (NodedSurface.sigma Y).S} (hK : IsCompact K) (hKn : ∀ q ∈ K, q ∉ (NodedSurface.sigma Y).nodalPts) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 ∧ ∀ q ∈ K, ∀ x : nodalPts (Y q.1), q.2 ∉ (𝓕.T.F q.1).𝒟.disk x r₀ := by
  refine hK.induction_on (p := fun K => ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 ∧ ∀ q ∈ K, ∀ x : nodalPts (Y q.1), q.2 ∉ (𝓕.T.F q.1).𝒟.disk x r₀) ⟨1, one_pos, le_rfl, fun q hq => hq.elim⟩
    (fun s t hst ⟨r, h1, h2, h3⟩ => ⟨r, h1, h2, fun q hq => h3 q (hst hq)⟩) (fun s t ⟨r, h1, h2, h3⟩ ⟨r', h1', h2', h3'⟩ => ⟨min r r', lt_min h1 h1', (min_le_left _ _).trans h2, fun q hq x hx => ?_⟩) fun q hq => ?_
  · rcases hq with hq | hq
    · exact h3 q hq x ⟨hx.1, hx.2.trans_le (min_le_left _ _)⟩
    · exact h3' q hq x ⟨hx.1, hx.2.trans_le (min_le_right _ _)⟩
  · obtain ⟨c, q⟩ := q
    obtain ⟨r₀, hr, hr1, hr2⟩ := exists_small_radius (𝓕.T.F c).𝒟 (q := q) fun x h => hKn _ hq (mem_nodalPts_sigma.2 (h ▸ x.2))
    have near : ∀ᶠ q in 𝓝 q, ∀ x, q ∉ (𝓕.T.F c).𝒟.disk x r₀ := eventually_all.2 fun x =>
      Filter.mem_of_superset ((isClosed_cdisk x hr1).isOpen_compl.mem_nhds (hr2 x)) fun q hq h => hq (disk_subset_cdisk _ _ h)
    refine ⟨pieceMk c '' {q | ∀ x, q ∉ (𝓕.T.F c).𝒟.disk x r₀}, mem_nhdsWithin_of_mem_nhds ((isOpenEmbedding_pieceMk (Y := Y) c).image_mem_nhds.2 near), r₀, hr, hr1, ?_⟩
    rintro _ ⟨q', h, rfl⟩ x
    exact h x

variable {I' : Type} [Fintype I'] {Y' : I' → NodalSurface 0} {C' : BuildingData H (NodedSurface.sigma Y')} {e : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S}
  (S : ∀ c, VaryGluing (𝓕.T.F c) (D c) τ₀) {A : ∀ c, Set (Y c).nodes}

/-- **The maps `θ`** on a compact set `K₁` of the piece: `θ_b(y)` is a point of the building before gluing which represents the image `ϑ(e(y))` in the glued surface, and `u_z(e(y))` is the value of the glued map at this point.
The set `e(K₁)` has to be off the nodal points only, so `K₁` may contain free punctures which are free punctures of the building, with their discs; `Z` is a finite set, for example the nodal points, or the nodal points and punctures. -/
theorem exists_pieceTheta_off [T2Space Q] (hR : C'.IsRestr B e) (hA : ∀ c, ∀ x : nodalPts (Y c), nodeOf x ∈ A c → ∀ w ∈ OΛ c, ∀ z, ((D c).Γ x).G (w, z) = z) (hβ : IsCutoff β) (v₀ : (ZSp δ hB N) 0)
    {K₁ : Set (NodedSurface.sigma Y').S} (hK : IsCompact K₁) {Z : Set (NodedSurface.sigma Y).S} (hZ : Z.Finite) (hZn : (NodedSurface.sigma Y).nodalPts ⊆ Z) (hEn : ∀ y ∈ K₁, e y ∉ Z) :
    ∃ (θ : (∀ c, (𝓕.S.G c).Param) × Λ → (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S) (V : Set ((∀ c, (𝓕.S.G c).Param) × Λ)) (K₀ : Set (NodedSurface.sigma Y).S),
      IsOpen V ∧ (0, τ₀) ∈ V ∧ IsCompact K₀ ∧ (∀ x ∈ K₀, x ∉ Z) ∧
      (∀ b ∈ V, ∀ y ∈ K₁, ContMDiffAt (𝓘(ℝ, (∀ c, (𝓕.S.G c).Param) × Λ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ (fun q : ((∀ c, (𝓕.S.G c).Param) × Λ) × (NodedSurface.sigma Y').S => θ q.1 q.2) (b, y) ∧ θ b y ∈ K₀) ∧
      (∀ᶠ τ in 𝓝 τ₀, ∀ y ∈ K₁, θ (0, τ) y = e y) ∧
      ∀ᶠ z : Λ × (𝓕.PSp N hB) 0 in 𝓝 (τ₀, 𝓕.pZero N hB v₀), ∀ y ∈ K₁, sumVal L β S A z (e y) = splitV L β S z (e y) ∧
        splitV L β S z (e y) = tShift (-gluedShift z.2.1.1 (flo hB (θ (𝓕.famPar z.2, z.1) y))) (repVal 𝓕.𝔅 L β z.2.1 (θ (𝓕.famPar z.2, z.1) y)) ∧
        ∃ q ∈ (𝓕.T.F (e y).1).𝒟.dom ((𝓕.T.F (e y).1).c .exponential ((S (e y).1).o (splitPar 𝓕 (e y).1 z))), θ (𝓕.famPar z.2, z.1) y = ⟨(e y).1, q⟩ ∧
          (𝓕.T.F (e y).1).𝒟.proj ((𝓕.T.F (e y).1).c .exponential ((S (e y).1).o (splitPar 𝓕 (e y).1 z))) q = (S (e y).1).map (splitPar 𝓕 (e y).1 z) (e y).2 := by
  have hreg := center_glueReg (𝓕 := 𝓕) (hB := hB) v₀
  have hfam := center_famPar (𝓕 := 𝓕) (hB := hB) v₀
  have hz : ∀ c, 𝓕.famPar (𝓕.pZero N hB v₀) c = 0 := 𝓕.famPar_zero v₀
  have he : Continuous e := hR.emb.smooth.continuous
  obtain ⟨r₀, hr, hr1, hr2⟩ := exists_core_radius 𝓕 (hK.image he) (by rintro _ ⟨y, hy, rfl⟩ h; exact hEn y hy (hZn h))
  have hr3 : ∀ y ∈ K₁, ∀ x, (e y).2 ∉ (𝓕.T.F (e y).1).𝒟.disk x r₀ := fun y hy => hr2 _ ⟨y, hy, rfl⟩
  choose th t1 t2 t3 using fun c => (S c).core r₀ hr hr1
  let ParT := (∀ c, (𝓕.S.G c).Param) × Λ
  let θ : ParT → (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S := fun b y => ⟨(e y).1, th (e y).1 ((b.2, b.1 (e y).1), (e y).2)⟩
  have cb : ∀ c, Tendsto (fun b : ParT => ((b.2, b.1 c) : Λ × (𝓕.T.F c).Param)) (𝓝 (0, τ₀)) (𝓝 (τ₀, 0)) := fun c =>
    (continuous_snd.prodMk ((continuous_apply c).comp continuous_fst)).tendsto ((0, τ₀) : ParT)
  have hsm : ∀ᶠ b : ParT in 𝓝 (0, τ₀), ∀ y ∈ K₁, ContMDiffAt (𝓘(ℝ, ParT).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ (fun q : ParT × (NodedSurface.sigma Y').S => θ q.1 q.2) (b, y) := by
    filter_upwards [eventually_all.2 fun c => (cb c).eventually (t1 c)] with b hb y hy
    obtain ⟨c, q, hq⟩ : ∃ c, ∃ q : (Y c).S, e y = ⟨c, q⟩ := ⟨_, _, rfl⟩
    have hq3 : ∀ x, q ∉ (𝓕.T.F c).𝒟.disk x r₀ := by have := hr3 y hy; rw [hq] at this; exact this
    have hopen : ∀ᶠ y' in 𝓝 y, ∃ q', e y' = ⟨c, q'⟩ := by
      have h2 : IsOpen (range (pieceMk (Y := Y) c)) := (isOpenEmbedding_pieceMk (Y := Y) c).isOpen_range
      filter_upwards [he.continuousAt.eventually (h2.mem_nhds ⟨q, hq.symm⟩)] with y' ⟨q', h3⟩ using ⟨q', h3.symm⟩
    have hmk : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (fun y : (Y c).S => (⟨c, y⟩ : (NodedSurface.sigma Y).S)) := contMDiff_sigmaMk (M := fun c => (Y c).S) (J₀ := 𝓘(ℝ, E2)) c
    have h1 : ContMDiffAt (𝓘(ℝ, ParT).prod 𝓘(ℝ, E2)) (𝓘(ℝ, Λ × (𝓕.T.F c).Param).prod 𝓘(ℝ, E2)) ∞ (fun q : ParT × (NodedSurface.sigma Y').S => (((q.1.2, q.1.1 c) : Λ × (𝓕.T.F c).Param), pieceRetr Y c (e q.2))) (b, y) := by
      refine ContMDiffAt.prodMk ?_ ?_
      · have h2 : ContDiff ℝ ∞ fun b : ParT => ((b.2, b.1 c) : Λ × (𝓕.T.F c).Param) := contDiff_snd.prodMk ((ContinuousLinearMap.proj (R := ℝ) (φ := fun c => (𝓕.S.G c).Param) c).contDiff.comp contDiff_fst)
        exact ContMDiffAt.comp (b, y) h2.contMDiff.contMDiffAt contMDiffAt_fst
      · exact ContMDiffAt.comp (b, y) ((contMDiff_pieceRetr c).comp hR.emb.smooth).contMDiffAt contMDiffAt_snd
    have hret : pieceRetr Y c (e y) = q := by rw [hq, pieceRetr_mk]
    have h3 := ContMDiffAt.comp (b, y) hmk.contMDiffAt (ContMDiffAt.comp (g := th c) (b, y) (by rw [hret]; exact (hb c q hq3).1) h1)
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [(continuous_snd.tendsto (b, y)).eventually hopen] with q' ⟨q₁, h4⟩
    change θ q'.1 q'.2 = (⟨c, th c ((q'.1.2, q'.1.1 c), pieceRetr Y c (e q'.2))⟩ : (NodedSurface.sigma Y).S)
    rw [h4, pieceRetr_mk]
    change (⟨(e q'.2).1, th (e q'.2).1 ((q'.1.2, q'.1.1 (e q'.2).1), (e q'.2).2)⟩ : (NodedSurface.sigma Y).S) = _
    have key : ∀ y₀ : (NodedSurface.sigma Y).S, y₀ = ⟨c, q₁⟩ → (⟨y₀.1, th y₀.1 ((q'.1.2, q'.1.1 y₀.1), y₀.2)⟩ : (NodedSurface.sigma Y).S) = ⟨c, th c ((q'.1.2, q'.1.1 c), q₁)⟩ := by
      rintro _ rfl; rfl
    exact key _ h4
  have hid : ∀ᶠ b : ParT in 𝓝 (0, τ₀), b.1 = 0 → ∀ y ∈ K₁, θ b y = e y := by
    filter_upwards [eventually_all.2 fun c => (cb c).eventually (t3 c)] with b hb h0 y hy
    have h1 := hb (e y).1 (by rw [h0]; rfl) _ (hr3 y hy)
    exact congrArg (Sigma.mk (e y).1) h1
  have hG : IsOpen Zᶜ := hZ.isClosed.isOpen_compl
  obtain ⟨K₀, k1, k2, k3⟩ := exists_compact_between (hK.image he) hG (by rintro _ ⟨x, hx, rfl⟩; exact hEn x hx)
  have hK0 : ∀ᶠ b : ParT in 𝓝 (0, τ₀), ∀ y ∈ K₁, θ b y ∈ K₀ := by
    refine hK.eventually_forall_of_forall_eventually (P := fun b y => θ b y ∈ K₀) fun y hy => ?_
    have h1 : Tendsto (fun q : ParT × (NodedSurface.sigma Y').S => θ q.1 q.2) (𝓝 ((0, τ₀), y)) (𝓝 (θ (0, τ₀) y)) := (hsm.self_of_nhds y hy).continuousAt
    rw [hid.self_of_nhds rfl y hy] at h1
    exact h1.eventually (mem_interior_iff_mem_nhds.1 (k2 ⟨y, hy, rfl⟩))
  obtain ⟨V, v1, v2, v3⟩ := _root_.mem_nhds_iff.1 (hsm.and hK0)
  refine ⟨θ, V, K₀, v2, v3, k1, fun x hx h => k3 hx h, fun b hb y hy => ⟨(v1 hb).1 y hy, (v1 hb).2 y hy⟩, ?_, ?_⟩
  · have h1 : Tendsto (fun τ : Λ => ((0, τ) : ParT)) (𝓝 τ₀) (𝓝 (0, τ₀)) := (Continuous.prodMk_right _).tendsto _
    filter_upwards [h1.eventually hid] with τ h y hy using h rfl y hy
  · have cs : ∀ c, Tendsto (splitPar (Λ := Λ) 𝓕 c) (𝓝 (τ₀, 𝓕.pZero N hB v₀)) (𝓝 (τ₀, 0)) := fun c => by
      have h1 := (continuousAt_splitPar (Λ := Λ) (c := c) (τ₀ := τ₀) hreg.mem).tendsto
      rwa [show splitPar 𝓕 c (τ₀, 𝓕.pZero N hB v₀) = (τ₀, 0) from Prod.ext rfl (hz c)] at h1
    have hfl : ∀ᶠ z : Λ × (𝓕.PSp N hB) 0 in 𝓝 (τ₀, 𝓕.pZero N hB v₀), ∀ y ∈ K₁, flo hB (θ (𝓕.famPar z.2, z.1) y) = flo hB (e y) := by
      have h1 : ∀ᶠ b : ParT in 𝓝 (0, τ₀), ∀ y ∈ K₁, flo hB (θ b y) = flo hB (e y) := by
        refine hK.eventually_forall_of_forall_eventually (P := fun b y => flo hB (θ b y) = flo hB (e y)) fun y hy => ?_
        have h1 : Tendsto (fun q : ParT × (NodedSurface.sigma Y').S => θ q.1 q.2) (𝓝 ((0, τ₀), y)) (𝓝 (θ (0, τ₀) y)) := (hsm.self_of_nhds y hy).continuousAt
        rw [hid.self_of_nhds rfl y hy] at h1
        have h2 : Tendsto (fun q : ParT × (NodedSurface.sigma Y').S => e q.2) (𝓝 ((0, τ₀), y)) (𝓝 (e y)) := (he.comp continuous_snd).tendsto _
        have h3 := (IsLocallyConstant.iff_eventually_eq _).1 hB.floor_const (e y)
        filter_upwards [h1.eventually h3, h2.eventually h3] with q a b using Fin.ext (a.trans b.symm)
      have h2 : Tendsto (fun z : Λ × (𝓕.PSp N hB) 0 => ((𝓕.famPar z.2, z.1) : ParT)) (𝓝 (τ₀, 𝓕.pZero N hB v₀)) (𝓝 (0, τ₀)) := by
        refine Tendsto.prodMk_nhds (tendsto_pi_nhds.2 fun c => ?_) (continuous_fst.tendsto _)
        exact (continuous_snd.tendsto _).comp (cs c)
      exact h2.eventually h1
    filter_upwards [hfl, eventually_all.2 fun c => (cs c).eventually (t1 c), eventually_all.2 fun c => (cs c).eventually (S c).eventually_partGood,
      eventually_all.2 fun c => eventually_splitVal (L := L) (β := β) (S c) hβ hreg hfam (hz c)] with z a1 a2 a3 a4 y hy
    obtain ⟨-, b1, b2, b3, -⟩ := a2 (e y).1 (e y).2 (hr3 y hy)
    refine ⟨partVal_eq (S (e y).1) (hA _) (a3 _) b1, ?_, _, b2, rfl, b3⟩
    rw [a1 y hy]
    exact (a4 (e y).1).2.2.2 _ _ _ b2 b3

/-- **The maps `θ`** on a compact part of the core of the piece, off the punctures. -/
theorem exists_pieceTheta [T2Space Q] (hR : C'.IsRestr B e) (hA : ∀ c, ∀ x : nodalPts (Y c), nodeOf x ∈ A c → ∀ w ∈ OΛ c, ∀ z, ((D c).Γ x).G (w, z) = z) (hβ : IsCutoff β) (v₀ : (ZSp δ hB N) 0)
    {K₁ : Set (NodedSurface.sigma Y').S} (hK : IsCompact K₁) (hKn : ∀ q ∈ K₁, q ∉ C'.punct ∪ (NodedSurface.sigma Y').nodalPts) :
    ∃ (θ : (∀ c, (𝓕.S.G c).Param) × Λ → (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S) (V : Set ((∀ c, (𝓕.S.G c).Param) × Λ)) (K₀ : Set (NodedSurface.sigma Y).S),
      IsOpen V ∧ (0, τ₀) ∈ V ∧ IsCompact K₀ ∧ (∀ x ∈ K₀, x ∉ B.punct ∪ (NodedSurface.sigma Y).nodalPts) ∧
      (∀ b ∈ V, ∀ y ∈ K₁, ContMDiffAt (𝓘(ℝ, (∀ c, (𝓕.S.G c).Param) × Λ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ (fun q : ((∀ c, (𝓕.S.G c).Param) × Λ) × (NodedSurface.sigma Y').S => θ q.1 q.2) (b, y) ∧ θ b y ∈ K₀) ∧
      (∀ᶠ τ in 𝓝 τ₀, ∀ y ∈ K₁, θ (0, τ) y = e y) ∧
      ∀ᶠ z : Λ × (𝓕.PSp N hB) 0 in 𝓝 (τ₀, 𝓕.pZero N hB v₀), ∀ y ∈ K₁, sumVal L β S A z (e y) = splitV L β S z (e y) ∧
        splitV L β S z (e y) = tShift (-gluedShift z.2.1.1 (flo hB (θ (𝓕.famPar z.2, z.1) y))) (repVal 𝓕.𝔅 L β z.2.1 (θ (𝓕.famPar z.2, z.1) y)) ∧
        ∃ q ∈ (𝓕.T.F (e y).1).𝒟.dom ((𝓕.T.F (e y).1).c .exponential ((S (e y).1).o (splitPar 𝓕 (e y).1 z))), θ (𝓕.famPar z.2, z.1) y = ⟨(e y).1, q⟩ ∧
          (𝓕.T.F (e y).1).𝒟.proj ((𝓕.T.F (e y).1).c .exponential ((S (e y).1).o (splitPar 𝓕 (e y).1 z))) q = (S (e y).1).map (splitPar 𝓕 (e y).1 z) (e y).2 :=
  exists_pieceTheta_off S hR hA hβ v₀ hK (hB.finite_punct.union (NodedSurface.sigma Y).finite_nodalPts) subset_union_right fun y hy h => hKn y hy (hR.of_mem_ends hB h)

end SFT
