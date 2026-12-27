import SFT.Perturbation.CylinderGerm
import SFT.Building.SphereCoord
import SFT.Building.ConstraintFunction
import SFT.Building.CRDomain

/-!
# The trivial cylinders of a building in a family of complex structures

Sources: Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3, 8 and 13; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1.

Let `j(v)` be the complex structures of a family at a building `B`.

* `IsCylGerm G`: in all coordinates with the germs `ζ exp G_x(v, ζ)` at the punctures `x` of the trivial cylinders these cylinders are linear for `j(v)` near the punctures, uniformly in `v`; their coordinates depend continuously on `v`.
* **`exists_isCylGerm`**: such germs exist, smooth in `v` and holomorphic in `ζ`.
* **`IsCylGerm.exists_cylData`**: so the trivial cylinders are data for `exists_partGluing`, also if the structure varies on them and the discs of the family are not linear.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface BuildingFamily Perturbation

variable {E₀ : Type} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E₀ Q] [IsManifold 𝓘(ℝ, E₀) ∞ Q] {n : ℕ} {H : StableHamiltonian E₀ Q n}
  {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {m : ℕ} {δ₀ : OrbitsStar H → ℝ} {P F₀ : Set (NodedSurface.sigma Y).S}

variable (𝓕 : BuildingFamily B P F₀)

/-- The structure `j(v)` on the surface of the building. -/
def famJ (v : 𝓕.DefPar) : AlmostComplexStructure E2 (NodedSurface.sigma Y).S := sigmaACS fun c => (𝓕.S.G c).𝔡.j (v c)

theorem famJ_zero : famJ 𝓕 0 = (NodedSurface.sigma Y).j := congrArg sigmaACS (funext fun c => (𝓕.S.G c).𝔡.j_zero)

theorem eventually_mem_V : ∀ᶠ v in 𝓝 (0 : 𝓕.DefPar), ∀ c, v c ∈ (𝓕.S.G c).𝔡.V :=
  eventually_all.2 fun c => (continuous_apply c).continuousAt.eventually ((𝓕.S.G c).𝔡.isOpen_V.mem_nhds (𝓕.S.G c).𝔡.zero_mem)

/-- The structures are a smooth family. -/
theorem smoothJ_famJ {v : 𝓕.DefPar} (hv : ∀ c, v c ∈ (𝓕.S.G c).𝔡.V) : SmoothJ (famJ 𝓕) v :=
  smoothFamilyAt_sigma (A := fun c (v : 𝓕.DefPar) x => ((𝓕.S.G c).𝔡.j (v c)).J x) fun c =>
    SmoothFamilyAt.comp (τ := fun v : 𝓕.DefPar => v c) ((𝓕.S.G c).𝔡.smooth _ (hv c)) (contDiffAt_pi.1 contDiffAt_id c)

/-- The structures are constant near the ends. -/
theorem exists_famJ_const (u : RawEnd B) : ∃ N ∈ 𝓝 u.pt, ∀ᶠ v in 𝓝 (0 : 𝓕.DefPar), ∀ x ∈ N, (famJ 𝓕 v).J x = (NodedSurface.sigma Y).j.J x := by
  have key : ∀ (c : I) (x₀ : (Y c).S), x₀ ∈ (markedPieces B P c).Z → ∃ N ∈ 𝓝 (⟨c, x₀⟩ : (NodedSurface.sigma Y).S), ∀ᶠ v in 𝓝 (0 : 𝓕.DefPar), ∀ x ∈ N, (famJ 𝓕 v).J x = (NodedSurface.sigma Y).j.J x := fun c x₀ hx => by
    obtain ⟨U, hU, hZ, h1⟩ := (𝓕.S.G c).𝔡.constant
    have ho : IsOpen (Sigma.mk (β := fun c => (Y c).S) c '' U) := isOpenMap_sigmaMk (σ := fun c => (Y c).S) U hU
    refine ⟨Sigma.mk (β := fun c => (Y c).S) c '' U, ho.mem_nhds ⟨x₀, hZ hx, rfl⟩, (eventually_mem_V 𝓕).mono fun v hv => ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact h1 _ (hv c) x hx
  rcases u with ⟨c, x⟩ | z
  · exact key c x.1 (Or.inr x.2)
  · exact key z.1.1 z.1.2 (Or.inl (mem_marks_markedPieces.2 (Or.inl (z.2.elim (fun h => Or.inl (Or.inl h)) Or.inr))))

theorem HolCurve.congr {M : Type} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M] {k k' : AlmostComplexStructure E2 M} {g : ℂ → M} {t : ℂ} (h : HolCurve k g t) (e : k.J (g t) = k'.J (g t)) : HolCurve k' g t := by
  obtain ⟨T, h1, h2⟩ := h
  exact ⟨T, h1, fun v => (h2 v).trans (congrArg (fun L : E2 →L[ℝ] E2 => L (T v)) e)⟩

/-- A component lies in one of the surfaces `Y c`. -/
theorem fst_eq_of_mem {x y : (NodedSurface.sigma Y).S} (h : y ∈ connectedComponent x) : y.1 = x.1 := by
  classical
  let _ : TopologicalSpace I := ⊥
  have : DiscreteTopology I := ⟨rfl⟩
  have hc : Continuous fun q : (NodedSurface.sigma Y).S => (q.1 : I) := continuous_sigma fun c => continuous_const
  exact isPreconnected_connectedComponent.constant hc.continuousOn h mem_connectedComponent

theorem famJ_congr {v v' : 𝓕.DefPar} {x : (NodedSurface.sigma Y).S} (h : v x.1 = v' x.1) : (famJ 𝓕 v).J x = (famJ 𝓕 v').J x :=
  congrArg (fun w => ((𝓕.S.G x.1).𝔡.j w).J x.2) h

/-- A statement near `(v₀, 0)` holds on one disc for all `v` near `v₀`. -/
theorem exists_ball_of_eventually {W : Type} [TopologicalSpace W] {w₀ : W} {p : W → ℂ → Prop} (h : ∀ᶠ q : W × ℂ in 𝓝 (w₀, (0 : ℂ)), p q.1 q.2) : ∃ r > 0, ∀ᶠ w in 𝓝 w₀, ∀ ζ, ‖ζ‖ < r → p w ζ := by
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 h
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1 hV
  exact ⟨r, hr, by filter_upwards [hU] with w hw ζ hζ using hUV (show (w, ζ) ∈ U ×ˢ V from ⟨hw, hrV (mem_ball_zero_iff.2 hζ)⟩)⟩

/-- **The coordinates of one cylinder.** `x`, `y` are the ends of a trivial cylinder, `V'`, `V` the germs at `x` and `y`, and `g₁(v, ·)`, `g₂(v, ·)` the inverses of its coordinates for `j(v)`. -/
structure IsPairGerm (x y : RawEnd B) (V' V : 𝓕.DefPar × ℂ → ℂ) (g₁ g₂ : 𝓕.DefPar → ℂ → (NodedSurface.sigma Y).S) : Prop where
  /-- The coordinates are holomorphic for `j(v)` and continuous in `(v, t)`. -/
  hol : ∀ᶠ v in 𝓝 (0 : 𝓕.DefPar), ∀ t, (g₁ v t ∈ connectedComponent x.pt ∧ HolCurve (famJ 𝓕 v) (g₁ v) t ∧ ContinuousAt (fun q : 𝓕.DefPar × ℂ => g₁ q.1 q.2) (v, t)) ∧
    g₂ v t ∈ connectedComponent x.pt ∧ HolCurve (famJ 𝓕 v) (g₂ v) t ∧ ContinuousAt (fun q : 𝓕.DefPar × ℂ => g₂ q.1 q.2) (v, t)
  /-- In discs with the germs `V'`, `V` the cylinder is linear, with the constant `ρ⁻¹`. -/
  cyl : ∀ r > 0, ∃ ρ₀ > 0, ∀ᶠ v in 𝓝 (0 : 𝓕.DefPar), ∀ g : RawEnd B → ℂ → ℂ, IsDiscMap (g x) → IsDiscMap (g y) →
    (∀ ζ, ‖ζ‖ < r → g x ζ = ζ * Complex.exp (V' (v, ζ))) → (∀ ζ, ‖ζ‖ < r → g y ζ = ζ * Complex.exp (V (v, ζ))) → ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₀ →
      ((discsAt 𝓕.𝔅 RawEnd.pt g).scale ρ).IsCyl (connectedComponent x.pt) x y (g₁ v) (g₂ v) (ρ : ℂ)⁻¹

theorem exists_pairGerm (hB : B.IsBuilding m δ₀) {x y : RawEnd B} (h : B.IsCylPair x.pt y.pt) :
    ∃ (V V' : 𝓕.DefPar × ℂ → ℂ) (g₁ g₂ : 𝓕.DefPar → ℂ → (NodedSurface.sigma Y).S), IsHolFam V 0 ∧ IsHolFam V' 0 ∧ IsPairGerm 𝓕 x y V' V g₁ g₂ := by
  obtain ⟨φ, φ', hφ⟩ := h.exists_cylCoord hB
  obtain ⟨N₁, hN₁, h1⟩ := exists_famJ_const 𝓕 x
  obtain ⟨N₂, hN₂, h2⟩ := exists_famJ_const 𝓕 y
  have e := connectedComponent_eq h.2.2.1
  obtain ⟨Φ, Φ', V, V', c1, -, -, c4, c5, c6, c7, c8⟩ := exists_family_cylCoord_cont (X := NodedSurface.sigma Y) (j := famJ 𝓕) (t₀ := 0) (a := y.pt) (b := x.pt) (e ▸ h.2.2.2.1) (e ▸ mem_connectedComponent) (h.ne hB) (famJ_zero 𝓕)
    ((eventually_mem_V 𝓕).mono fun v hv => smoothJ_famJ 𝓕 hv) (N := N₁ ∪ N₂) (mem_of_superset hN₂ subset_union_right) (mem_of_superset hN₁ subset_union_left)
    (by filter_upwards [h1, h2] with v a1 a2 p hp using hp.elim (a1 p) (a2 p)) hφ (𝓕.𝔅.isHolChart y.pt_mem).1 (𝓕.𝔅.isHolChart x.pt_mem).1
  refine ⟨V, V', fun v => (Φ' v).symm, fun v => (Φ v).symm, c4, c5, ?_, fun r hr => ?_⟩
  · filter_upwards [c1, c8] with v a1 a8
    have t1 : ∀ t, t ∈ (Φ v).target := fun t => a1.target ▸ mem_univ t
    have t2 : ∀ t, t ∈ (Φ' v).target := fun t => a1.target' ▸ mem_univ t
    have hsrc : (Φ v).source = connectedComponent x.pt \ {x.pt} := a1.source.trans (congrArg (· \ {x.pt}) e.symm)
    have m1 : ∀ t, (Φ v).symm t ∈ connectedComponent x.pt := fun t => (hsrc.subset ((Φ v).map_target (t1 t))).1
    have inv : ∀ w : ℂ, w ≠ 0 → (Φ' v).symm w = (Φ v).symm w⁻¹ := a1.inv
    have m2 : ∀ t, (Φ' v).symm t ∈ connectedComponent x.pt := fun t => by
      rcases eq_or_ne t 0 with rfl | ht
      · have h0 : (Φ' v).symm 0 = x.pt := (congrArg (Φ' v).symm a1.neg.2.1.symm).trans ((Φ' v).left_inv a1.neg.1)
        rw [h0]; exact mem_connectedComponent
      · rw [inv t ht]; exact m1 _
    exact fun t => ⟨⟨m2 t, a1.neg.holCurve_symm (t2 t), (a8 t).2⟩, m1 t, a1.pos.holCurve_symm (t1 t), (a8 t).1⟩
  obtain ⟨r₁, hr₁, d1⟩ := exists_ball_of_eventually (p := fun v ζ => Φ v ((𝓕.𝔅.chart y.pt).symm ζ) = ζ * Complex.exp (V (v, ζ))) c6
  obtain ⟨r₂, hr₂, d2⟩ := exists_ball_of_eventually (p := fun v ζ => Φ' v ((𝓕.𝔅.chart x.pt).symm ζ) = ζ * Complex.exp (V' (v, ζ))) c7
  obtain ⟨ρ₁, hρ₁, d3⟩ := eventually_small c4 (lt_min hr hr₁)
  obtain ⟨ρ₂, hρ₂, d4⟩ := eventually_small c5 (lt_min hr hr₂)
  refine ⟨min 1 (min ρ₁ ρ₂), lt_min one_pos (lt_min hρ₁ hρ₂), ?_⟩
  filter_upwards [c1, d1, d2, d3, d4] with v a1 a2 a3 a4 a5
  intro g hgx hgy e1 e2 ρ hρ hρ'
  have l1 := hρ'.trans (min_le_right _ _)
  refine (isCyl_of_germ hB h hgx hgy a1 hρ (hρ'.trans (min_le_left _ _)) (fun z _ hz => ?_) fun z _ hz => ?_).1
  · have h3 := a5 _ hgx (fun ζ hζ => e1 ζ (hζ.trans_le (min_le_left _ _))) z (hz.trans_le (l1.trans (min_le_right _ _)))
    rw [a3 z (h3.trans_le (min_le_right _ _)), e1 z (h3.trans_le (min_le_left _ _))]
  · have h3 := a4 _ hgy (fun ζ hζ => e2 ζ (hζ.trans_le (min_le_left _ _))) z (hz.trans_le (l1.trans (min_le_left _ _)))
    rw [a2 z (h3.trans_le (min_le_right _ _)), e2 z (h3.trans_le (min_le_left _ _))]

/-- **The germs of the coordinates of the trivial cylinders.** `G c x` is a function of the parameter of the surface `Y c` and of `ζ`; it depends on nothing else. -/
def IsCylGerm (G : ∀ c, (Y c).S → (𝓕.S.G c).𝔡.E × ℂ → ℂ) : Prop :=
  ∀ x y : RawEnd B, B.IsCylPair x.pt y.pt → ∃ g₁ g₂ : 𝓕.DefPar → ℂ → (NodedSurface.sigma Y).S, IsPairGerm 𝓕 x y (fun q => G x.pt.1 x.pt.2 (q.1 x.pt.1, q.2)) (fun q => G y.pt.1 y.pt.2 (q.1 y.pt.1, q.2)) g₁ g₂

/-- **Such germs exist**, smooth in the parameter and holomorphic in `ζ`. -/
theorem exists_isCylGerm (hB : B.IsBuilding m δ₀) : ∃ G : ∀ c, (Y c).S → (𝓕.S.G c).𝔡.E × ℂ → ℂ, (∀ c x, IsHolFam (G c x) 0) ∧ IsCylGerm 𝓕 G := by
  classical
  have h0 : IsHolFam (fun _ : 𝓕.DefPar × ℂ => (0 : ℂ)) 0 := ⟨Eventually.of_forall fun _ => contDiffAt_const, Eventually.of_forall fun _ => differentiableAt_const _⟩
  choose V V' g₁ g₂ hV hV' hr using fun i : {w : RawEnd B × RawEnd B // B.IsCylPair w.1.pt w.2.pt} => exists_pairGerm 𝓕 hB i.2
  -- the germ at a point
  have hG : ∀ z : (NodedSurface.sigma Y).S, ∃ G : 𝓕.DefPar × ℂ → ℂ, IsHolFam G 0 ∧ (∀ i, z = i.1.1.pt → G = V' i) ∧ ∀ i, z = i.1.2.pt → G = V i := fun z => by
    by_cases h1 : ∃ i : {w : RawEnd B × RawEnd B // B.IsCylPair w.1.pt w.2.pt}, z = i.1.1.pt
    · obtain ⟨i, rfl⟩ := h1
      refine ⟨_, hV' i, fun j hj => ?_, fun j hj => (Set.disjoint_left.1 hB.disjoint_punct j.2.2.1 (hj ▸ i.2.1)).elim⟩
      obtain rfl : i = j := Subtype.ext (Prod.ext (RawEnd.pt_injective hB hj) (RawEnd.pt_injective hB (i.2.unique_right hB (hj ▸ j.2))))
      rfl
    · by_cases h2 : ∃ i : {w : RawEnd B × RawEnd B // B.IsCylPair w.1.pt w.2.pt}, z = i.1.2.pt
      · obtain ⟨i, rfl⟩ := h2
        refine ⟨_, hV i, fun j hj => (h1 ⟨j, hj⟩).elim, fun j hj => ?_⟩
        obtain rfl : i = j := Subtype.ext (Prod.ext (RawEnd.pt_injective hB (i.2.unique_left hB (hj ▸ j.2))) (RawEnd.pt_injective hB hj))
        rfl
      · exact ⟨_, h0, fun j hj => (h1 ⟨j, hj⟩).elim, fun j hj => (h2 ⟨j, hj⟩).elim⟩
  choose Gz g1 g2 g3 using hG
  let π : ∀ c, (𝓕.S.G c).𝔡.E →L[ℝ] 𝓕.DefPar := fun c => ContinuousLinearMap.single ℝ (fun c => (𝓕.S.G c).𝔡.E) c
  have hπ : ∀ c w, π c w c = w := fun c w => Pi.single_eq_same (M := fun c => (𝓕.S.G c).𝔡.E) c w
  refine ⟨fun c x q => Gz ⟨c, x⟩ (π c q.1, q.2), fun c x => (g1 ⟨c, x⟩).comp_clm (π c) (map_zero _), fun x y hxy => ?_⟩
  -- only the parameter of the surface of `x` is used
  let κ : 𝓕.DefPar → 𝓕.DefPar := fun v => π x.pt.1 (v x.pt.1)
  have hκ : Continuous κ := (π x.pt.1).continuous.comp (continuous_apply _)
  have ht : Tendsto κ (𝓝 0) (𝓝 0) := by
    have h2 := hκ.tendsto 0
    rwa [show κ 0 = 0 from map_zero _] at h2
  have H := hr ⟨(x, y), hxy⟩
  refine ⟨fun v => g₁ ⟨(x, y), hxy⟩ (κ v), fun v => g₂ ⟨(x, y), hxy⟩ (κ v), ?_, fun r hr0 => ?_⟩
  · filter_upwards [ht.eventually H.hol] with v hv t
    have hJ : ∀ p ∈ connectedComponent x.pt, (famJ 𝓕 (κ v)).J p = (famJ 𝓕 v).J p := fun p hp => famJ_congr 𝓕 (by rw [fst_eq_of_mem hp]; exact hπ _ _)
    have hc : ContinuousAt (fun q : 𝓕.DefPar × ℂ => (κ q.1, q.2)) (v, t) := ((hκ.comp continuous_fst).prodMk continuous_snd).continuousAt
    obtain ⟨⟨a1, a2, a3⟩, b1, b2, b3⟩ := hv t
    exact ⟨⟨a1, a2.congr (hJ _ a1), ContinuousAt.comp (g := fun q : 𝓕.DefPar × ℂ => g₁ ⟨(x, y), hxy⟩ q.1 q.2) (f := fun q : 𝓕.DefPar × ℂ => (κ q.1, q.2)) a3 hc⟩, b1, b2.congr (hJ _ b1), ContinuousAt.comp (g := fun q : 𝓕.DefPar × ℂ => g₂ ⟨(x, y), hxy⟩ q.1 q.2) (f := fun q : 𝓕.DefPar × ℂ => (κ q.1, q.2)) b3 hc⟩
  · obtain ⟨ρ₀, hρ₀, h1⟩ := H.cyl r hr0
    refine ⟨ρ₀, hρ₀, ?_⟩
    filter_upwards [ht.eventually h1] with v hv g a1 a3 a2 a4
    refine hv g a1 a3 (fun ζ hζ => ?_) fun ζ hζ => ?_
    · rw [a2 ζ hζ, ← g2 _ ⟨(x, y), hxy⟩ rfl]; rfl
    · have key : ∀ c, c = x.pt.1 → π c (v c) = κ v := by rintro _ rfl; rfl
      rw [a4 ζ hζ, ← g3 _ ⟨(x, y), hxy⟩ rfl, ← key _ (fst_eq_of_mem hxy.2.2.1)]; rfl

variable {K : Type} [Finite K] {I' : K → Type} [∀ b, Finite (I' b)] {Y' : ∀ b, I' b → NodalSurface 0} {C : ∀ b, BuildingData H (NodedSurface.sigma (Y' b))} {k' : K → ℕ} {δ₁ : K → OrbitsStar H → ℝ}
  {e : ∀ b, (NodedSurface.sigma (Y' b)).S → (NodedSurface.sigma Y).S} (hC : ∀ b, (C b).IsBuilding (k' b) (δ₁ b)) (hR : ∀ b, (C b).IsRestr B (e b)) (hI : ∀ b, IsEmpty (IfacePair (C b)))

variable {𝓕} in
/-- **The trivial cylinders of a building in a family of complex structures**, as data for `exists_partGluing`, for all coordinates with the germs `G` for `|ζ| < r` and the discs `{|h_x| < ρ}`, `ρ ≤ ρ₀`, for all `v` near `0`. The maps `g₁`, `g₂` are holomorphic for `j(v)`
and continuous in `(v, t)`; the constants of the cylinders are `ρ⁻¹`. -/
theorem IsCylGerm.exists_cylData {G : ∀ c, (Y c).S → (𝓕.S.G c).𝔡.E × ℂ → ℂ} (hG : IsCylGerm 𝓕 G) (hB : B.IsBuilding m δ₀) (hcov : ∀ x, ¬ B.IsTrivialCyl x → x ∈ ⋃ b, range (e b)) (hnot : ∀ b y, ¬ B.IsTrivialCyl (e b y)) :
    ∃ (ι : Type) (_ : Finite ι) (l : List ι) (up : RawEnd B → Prop) (ℓ : RawEnd B → ℤ) (e₁ e₂ : ι → RawEnd B) (g₁ g₂ : 𝓕.DefPar → ι → ℂ → (NodedSurface.sigma Y).S), (∀ i, B.IsCylPair (e₁ i).pt (e₂ i).pt) ∧
      (⋃ i ∈ l, connectedComponent (e₁ i).pt) = {y | ∀ b, y ∉ range (e b)} ∧
      (∀ᶠ v in 𝓝 (0 : 𝓕.DefPar), ∀ i t, (B.IsTrivialCyl (g₁ v i t) ∧ HolCurve (sigmaACS fun c => (𝓕.S.G c).𝔡.j (v c)) (g₁ v i) t ∧ ContinuousAt (fun q : 𝓕.DefPar × ℂ => g₁ q.1 i q.2) (v, t)) ∧
        B.IsTrivialCyl (g₂ v i t) ∧ HolCurve (sigmaACS fun c => (𝓕.S.G c).𝔡.j (v c)) (g₂ v i) t ∧ ContinuousAt (fun q : 𝓕.DefPar × ℂ => g₂ q.1 i q.2) (v, t)) ∧
      ∀ r > 0, ∃ ρ₀ > 0, ∀ᶠ v in 𝓝 (0 : 𝓕.DefPar), ∀ g : RawEnd B → ℂ → ℂ, (∀ x : RawEnd B, B.IsTrivialCyl x.pt → IsDiscMap (g x) ∧ ∀ ζ, ‖ζ‖ < r → g x ζ = ζ * Complex.exp (G x.pt.1 x.pt.2 (v x.pt.1, ζ))) →
        ∀ (c : ∀ i, (Y i).nodes → ℂ) (ρ : ℝ), 0 < ρ → ρ ≤ ρ₀ →
          CylHypFree univ ((discsAt 𝓕.𝔅 RawEnd.pt g).scale ρ) (((rawPairs B c).scaleBy ρ).without (innerEnds hC hR hI)) (range Sum.inr) ⟨fun i => connectedComponent (e₁ i).pt, e₁, e₂, g₁ v, g₂ v, fun _ => (ρ : ℂ)⁻¹⟩ up ℓ l := by
  classical
  obtain ⟨ι, hι, l, up, ℓ, e₁, e₂, hp, hun, H1⟩ := exists_cylHypFree (𝔅 := 𝓕.𝔅) hC hR hI hB hcov hnot
  choose g₁ g₂ H using fun i => hG _ _ (hp i)
  have tr : ∀ i, ∀ w ∈ connectedComponent (e₁ i).pt, B.IsTrivialCyl w := fun i w hw => (BuildingData.isTrivialCyl_congr (connectedComponent_eq hw)).1 (hp i).2.2.2
  refine ⟨ι, hι, l, up, ℓ, e₁, e₂, fun v i => g₁ i v, fun v i => g₂ i v, hp, hun, ?_, fun r hr0 => ?_⟩
  · filter_upwards [eventually_all.2 fun i => (H i).hol] with v hv i t
    exact ⟨⟨tr i _ (hv i t).1.1, (hv i t).1.2⟩, tr i _ (hv i t).2.1, (hv i t).2.2⟩
  choose ρ₀ hρ₀ hr1 using fun i => (H i).cyl r hr0
  obtain ⟨ρ₁, hρ₁, hρ₁'⟩ : ∃ ρ > 0, ∀ i, ρ ≤ ρ₀ i := by
    have : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i, ρ ≤ ρ₀ i := eventually_all.2 fun i => nhdsWithin_le_nhds ((eventually_lt_nhds (hρ₀ i)).mono fun _ a => a.le)
    obtain ⟨ρ, a, b⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨ρ, b, a⟩
  refine ⟨ρ₁, hρ₁, ?_⟩
  filter_upwards [eventually_all.2 hr1] with v hv g hg c ρ hρ hρ'
  refine H1 ((discsAt 𝓕.𝔅 RawEnd.pt g).scale ρ) g (fun x p hp => And.left hp) _ _ _ (fun i => ?_) c ρ
  obtain ⟨a1, a2⟩ := hg (e₁ i) (hp i).2.2.2
  obtain ⟨a3, a4⟩ := hg (e₂ i) (tr i _ (hp i).2.2.1)
  exact hv i g a1 a3 a2 a4 ρ hρ (hρ'.trans (hρ₁' i))

end SFT
