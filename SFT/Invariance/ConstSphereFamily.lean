import SFT.Invariance.ConstSphereArea
import SFT.Invariance.ConstSphereGeneral
import SFT.Hamiltonian.PieceShift
import SFT.Building.PreUniformizer
import SFT.Perturbation.VisibleLimitsFinal
import SFT.Building.FiltrationLocal
import SFT.Perturbation.FloorsAlongFace

/-!
# The constant spheres as a family over `Q`

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1, 9 and 12.

Let `X` be a chart whose centre is a constant sphere with three marked points and the value `(r, q₀)`. There are no moduli of the domain, no nodes and no punctures, so a parameter of the chart is a map.

* `ChartData.IsConstCentre.ext_param`: a parameter is determined by its map; `exists_iso_const`: over a parameter with the constant map `(a, q)` the glued building is the constant building.
* `ChartData.IsConstCentre.fam`: the parameter `φ(w)` with the constant map `(r, e(q₀) + w)`; `φ(w) = p₀ + T w` for an sc-operator `T`.
* **`ChartData.IsConstCentre.eventually_famQ_mem`**: `φ(e(q) - e(q₀))` lies in the chart for `q` near `q₀`; `fldA_famOp`: the derivatives of the family are the vectors in the kernel of the linearization.
* **`ChartData.IsConstCentre.eventually_isHolomorphic_iff`**: near the centre the parameters of the holomorphic buildings are exactly the points `φ(e(q) - e(q₀))`.
* **`Building.isClosedEmbedding_constClass`**, **`Building.exists_isOpen_solutionSet_eq`**: the classes of the constant spheres are a closed subset of the space of stable buildings, homeomorphic to `Q` by the value, and an open and closed part of the space of solutions of `∂̄_J̃ = 0`.

Each holomorphic building with the invariant `sphereInv` is a constant sphere: `SFT/Invariance/MarkedSphere.lean`, `SFT/Invariance/ConstSphereClass.lean`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface BuildingFamily EndSystem EndSystem.EndBundle SFT.Filler Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

namespace ChartData.IsConstCentre

variable {X : ChartData δ} {r : ℝ} {q₀ : Q} (h : X.IsConstCentre r q₀)

include h

/-! ## 1. The parameters -/

theorem isEmpty_top : IsEmpty (Fin X.B.top) := by rw [h.top]; infer_instance

theorem isEmpty_node : IsEmpty (FloorNode X.B) := ⟨fun e => by have := node_mem e; rw [h.nodes] at this; exact this⟩

theorem not_iface (z z' : X.Srf.S) : ¬ X.B.IsIface z z' := fun hz => by have := hz.1; rw [h.nodes] at this; exact this

theorem subsingleton_par : Subsingleton (NPar X.B) := by
  have h4 : IsEmpty (IfacePair X.B) := ⟨fun z => h.not_iface _ _ z.2⟩
  have h5 : IsEmpty (FreePunct X.B) := ⟨fun z => by
    rcases z.2 with hz | hz
    · exact notMem_empty z.1 (h.neg ▸ hz)
    · exact notMem_empty z.1 (h.pos ▸ hz)⟩
  infer_instance

/-- A parameter of the chart is a map. -/
theorem eq_param (p : X.Sp 0) : p = ((0, 0, p.1.2.2), 0) := by
  have h1 := h.subsingleton_defPar
  have h2 := h.isEmpty_top
  have h3 := h.isEmpty_node
  exact Prod.ext (Prod.ext (Subsingleton.elim _ _) (Prod.ext (Subsingleton.elim _ _) rfl)) (Subsingleton.elim _ _)

theorem ext_map {v v' : (ZSp δ X.hB X.N) 0} (hv : ∀ y, mapOf δ X.𝓕.𝔅 X.L X.hB v y = mapOf δ X.𝓕.𝔅 X.L X.hB v' y) : v = v' :=
  Constraints.ext_mapOf (𝔅 := X.𝓕.𝔅) (L := X.L) (h.subsingleton_par.elim _ _) fun x _ => hv x

/-- **A parameter is determined by its map.** -/
theorem ext_param {p p' : X.Sp 0} (hp : ∀ y, mapOf δ X.𝓕.𝔅 X.L X.hB p.1.2.2 y = mapOf δ X.𝓕.𝔅 X.L X.hB p'.1.2.2 y) : p = p' := by
  rw [h.eq_param p, h.eq_param p', h.ext_map hp]

theorem mapOf_center (y : X.Srf.S) : mapOf δ X.𝓕.𝔅 X.L X.hB X.v₀ y = (r, X.L.emb q₀) := by
  rw [X.h₀.1 y (h.notMem_punct y), h.a, h.u]

omit h in
/-- The data of the centre with the constant map `(a, q)`. -/
def _root_.SFT.ChartData.constData (X : ChartData δ) (a : ℝ) (q : Q) : BuildingData H (NodedSurface.sigma X.Y) := { X.B with a := fun _ => a, u := fun _ => q }

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] h in
theorem _root_.SFT.area_const_zero {Y : NodedSurface} {om : Form E Q 2} (q : Q) (V : Set Y.S) [Nonempty Y.S] : Y.surfaceIntegral (V.indicator (pullOm om fun _ : Y.S => q)) = 0 := by
  have h1 : V.indicator (pullOm om fun _ : Y.S => q) = fun _ => 0 := by
    funext y
    by_cases hy : y ∈ V
    · rw [indicator_of_mem hy]; exact pullOm_eq_zero mfderiv_const
    · rw [indicator_of_notMem hy]
  rw [h1]
  exact surfaceIntegral_zero (X := Y.conn)

/-- **The constant maps are buildings.** -/
theorem isBuilding_constData (a : ℝ) (q : Q) : (X.constData a q).IsBuilding 3 (δ.δ 0).δ := by
  have hB := X.hB
  have hns : ∀ x, ¬ X.B.IsUnstable x := fun x hx => by
    have h1 := hB.stable x (fun ⟨_, z, hz, _⟩ => h.notMem_punct z (Or.inl hz)) hx
    have : Nonempty X.Srf.S := ⟨x⟩
    have h2 : X.B.area x = 0 := by rw [BuildingData.area, h.u]; exact area_const_zero q₀ _
    exact h1.ne' h2
  have har : ∀ x, (X.constData a q).area x = 0 := fun x => by
    have : Nonempty X.Srf.S := ⟨x⟩
    exact area_const_zero q _
  refine ⟨hB.finite_neg, hB.finite_mark, hB.finite_pos, hB.neg_mark, hB.neg_pos, hB.mark_pos, hB.free_nodal, hB.floor_const, hB.floor_le, hB.floor_node, hB.floor_neg, hB.floor_pos, hB.orbit_none, hB.orbit_iface, continuousOn_const, continuousOn_const,
    fun x _ _ => ⟨isHlocNear_of_contMDiffAt le_rfl (Eventually.of_forall fun _ => contMDiffAt_const), isHlocNear_of_contMDiffAt le_rfl (Eventually.of_forall fun _ => contMDiffAt_const)⟩,
    fun x y hxy => ?_, fun z hz => absurd (Or.inl hz) (h.notMem_punct z), fun z hz => absurd (Or.inr hz) (h.notMem_punct z), hB.angle_iface, hB.angle_empty, fun z z' v hv => ?_, fun x => (har x).ge, fun x _ hx => absurd hx (hns x), fun i hi => ?_⟩
  · have h1 := hxy.1
    rw [show (NodedSurface.sigma X.Y).nodes = ∅ from h.nodes] at h1
    exact absurd h1 (notMem_empty _)
  · have h1 : X.B.angle z z' = ∅ := hB.angle_empty z z' (h.not_iface z z')
    have h2 : v ∈ X.B.angle z z' := hv
    rw [h1] at h2; exact absurd h2 (notMem_empty _)
  · obtain ⟨x, hx, -⟩ := hB.nontrivial i hi
    exact ⟨x, hx, fun ⟨_, z, hz, _⟩ => h.notMem_punct z (Or.inl hz)⟩

/-- The constant building with the domain of the centre. -/
def constB (a : ℝ) (q : Q) : Building H 3 (δ.δ 0).δ := ⟨_, _, h.isBuilding_constData a q⟩

theorem mem_glueDom_zero' (v : (ZSp δ X.hB X.N) 0) : (((0 : Fin X.B.top → ℝ), (0 : FloorNode X.B → ℂ), v) : (GSp δ X.hB X.N) 0) ∈ glueDom X.hB := mem_glueDom_zero (a := 0) (fun e => by rw [Pi.zero_apply, norm_zero]; norm_num) v

theorem strJ_eq {p : X.Sp 0} (hp : p ∈ X.O) : (fun c => (X.𝓕.S.G c).𝔡.j (X.𝓕.parO p c).1.2) = fun c => (X.Y c).j := funext fun c => by
  have h3 : (X.𝓕.parO p c).1 = 0 := (optO_val _ ((goodAt hp).param c)).trans (by rw [h.eq_param p]; exact X.𝓕.famPar_zero _ c)
  rw [h3]; exact (X.𝓕.S.G c).𝔡.j_zero

/-- The glued map is the map of the parameter. -/
theorem glueMap_pr (p : X.Sp 0) (y : X.Srf.S) : glueMap X.β X.𝓕.𝔅 X.L (X.𝓕.agrees_parO p) p.1 (pr p y) = mapOf δ X.𝓕.𝔅 X.L X.hB p.1.2.2 y := by
  obtain ⟨⟨r', a', v⟩, d⟩ := p
  have h1 := h.eq_param ((r', a', v), d)
  obtain rfl : r' = 0 := congrArg (fun p : X.Sp 0 => p.1.1) h1
  obtain rfl : a' = 0 := congrArg (fun p : X.Sp 0 => p.1.2.1) h1
  exact glueMap_zero _ X.hβ v (h.notMem_punct y)

theorem gluePar_eq (p : X.Sp 0) : gluePar p.1 = 0 := by
  rw [h.eq_param p]; exact gluePar_center _

/-- **The domains of the glued buildings are the domain of the centre.** -/
theorem exists_domIso {p : X.Sp 0} (hp : p ∈ X.O) : ∃ e : (NodedSurface.sigma X.Y).Iso (glued p hp).dom, ∀ y, e.φ y = pr p y := by
  have key : ∀ (a : MultiPar X.Y) (k : ∀ c, AlmostComplexStructure E2 (X.Y c).S) (hk : ∀ c, (X.𝓕.𝔅.𝒟 c).AgreesOn (k c)), a = 0 → (k = fun c => (X.Y c).j) →
      ∃ e : (NodedSurface.sigma X.Y).Iso (MultiDisks.glued X.𝓕.𝔅.𝒟 a hk), ∀ y, e.φ y = MultiDisks.proj X.𝓕.𝔅.𝒟 a hk y := by
    rintro a k hk rfl rfl
    exact ⟨MultiDisks.gluedZeroIso X.𝓕.𝔅.𝒟 hk, fun _ => rfl⟩
  exact key _ _ (X.𝓕.agrees_parO p) (h.gluePar_eq p) (h.strJ_eq hp)

/-- **Over a parameter with the constant map `(a, q)`** the glued building is the constant building. -/
theorem exists_iso_const {p : X.Sp 0} (hp : p ∈ X.O) {a : ℝ} {q : Q} (hm : ∀ y, mapOf δ X.𝓕.𝔅 X.L X.hB p.1.2.2 y = (a, X.L.emb q)) : ∃ Φ : Building.Iso (h.constB a q) (glued p hp), ∀ y, Φ.φ.φ y = pr p y := by
  have h1 : withAngles δ X.B X.𝓕.𝔅 X.hB p.1.2.2 = X.B := by
    have h2 : angleOf δ X.𝓕.𝔅 X.hB p.1.2.2 = X.B.angle := funext fun z => funext fun z' => by
      rw [X.hB.angle_empty z z' (h.not_iface z z')]
      exact eq_empty_of_forall_notMem fun w hw => h.not_iface z z' ((mem_angleOf (𝔅 := X.𝓕.𝔅) δ).1 hw).1
    unfold withAngles
    rw [h2]
  have key : ∀ D : BuildingData H (NodedSurface.sigma X.Y), ∀ e : D = X.B, ∀ r : Fin D.top → ℝ, r = 0 →
      ∀ hG : (D.glue X.𝓕.𝔅.𝒟 (gluePar p.1) r (X.𝓕.agrees_parO p) (fun ζ => (glueMap X.β X.𝓕.𝔅 X.L (X.𝓕.agrees_parO p) p.1 ζ).1) (glueQ X.β X.𝓕.𝔅 X.L (X.𝓕.agrees_parO p) p.1)).IsBuilding 3 (δ.δ 0).δ,
      ∃ Φ : Building.Iso (h.constB a q) ⟨_, _, hG⟩, ∀ y, Φ.φ.φ y = pr p y := by
    rintro D rfl r hr hG
    refine exists_centerIso (B := X.constData a q) (h.isBuilding_constData a q) X.𝓕.𝔅.𝒟 (h.gluePar_eq p) hr (h.strJ_eq hp) (X.𝓕.agrees_parO p) (fun y _ => ?_) (fun y _ => ?_) hG
    · exact congrArg Prod.fst ((h.glueMap_pr p y).trans (hm y))
    · exact glueQ_eq _ (congrArg Prod.snd ((h.glueMap_pr p y).trans (hm y)))
  have h5 : p.1.1 = 0 := congrArg (fun p : X.Sp 0 => p.1.1) (h.eq_param p)
  have h6 := isBuilding hp
  exact key (withAngles δ X.B X.𝓕.𝔅 X.hB p.1.2.2) h1 p.1.1 h5 h6

/-! ## 2. The family -/

theorem exists_constOp : ∃ T : ScOperator (ScBanach.const (RN X.N)) ((endSystem δ X.hB).sp (ℝ × RN X.N) 3 (by norm_num)), ∀ m (w : RN X.N) y, (endSystem δ X.hB).ev (ℝ × RN X.N) (by norm_num) m y (T m w) = (0, w) :=
  EndSystem.exists_constOp (endSystem δ X.hB) (by norm_num) (fun _ => ContinuousLinearMap.inr ℝ ℝ (RN X.N)) (fun _ => contMDiff_const) (fun _ _ => Eventually.of_forall fun _ => rfl)
    (fun x hx => absurd (Or.inl hx) (h.notMem_pts x)) fun _ _ _ => rfl

/-- The operator `w ↦ T w`: the constant map `(0, w)` as a direction of the chart. -/
def famOp : ScOperator (ScBanach.const (RN X.N)) X.Sp where
  lvl m := ((0 : RN X.N →L[ℝ] (Fin X.B.top → ℝ)).prod ((0 : RN X.N →L[ℝ] (FloorNode X.B → ℂ)).prod ((0 : RN X.N →L[ℝ] NPar X.B).prod (h.exists_constOp.choose m)))).prod (0 : RN X.N →L[ℝ] X.𝓕.DefPar)
  incl_comm m c := Prod.ext (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (h.exists_constOp.choose.incl_comm m c)))) rfl

/-- **The parameter `φ(w) = p₀ + T w`** with the constant map `(r, e(q₀) + w)`. -/
def fam (w : RN X.N) : X.Sp 0 := X.center + h.famOp 0 w

theorem mapOf_fam (w : RN X.N) (y : X.Srf.S) : mapOf δ X.𝓕.𝔅 X.L X.hB (h.fam w).1.2.2 y = (r, X.L.emb q₀ + w) := by
  have h1 : (h.fam w).1.2.2 = pert (h.exists_constOp.choose 0 w) X.v₀ := ZSp.ext (h.subsingleton_par.elim _ _) rfl
  rw [h1, mapOf_pert, h.mapOf_center, h.exists_constOp.choose_spec 0 w y]
  exact Prod.ext (add_zero _) rfl

/-- **The field of the direction `T w`** is the constant `(0, w)`. So the derivative of the family `q ↦ φ(e(q) - e(q₀))` at `q₀` in the direction `ξ` has the field `(0, de(q₀) ξ)`; these are the fields of the vectors in the kernel of the linearization, see `Building.exists_kerEquiv_constSphere`. -/
theorem fldA_famOp (w : RN X.N) (y : X.Srf.S) : fldA X.𝓕.𝔅 X.L X.v₀ (h.famOp 0 w).1.2.2 y = (cvT X.N).symm (0, w) := by
  have h1 : fldP X.𝓕.𝔅 X.L X.v₀ (ZSp.par (h.famOp 0 w).1.2.2) y = 0 := by
    rw [h.subsingleton_par.elim (ZSp.par (h.famOp 0 w).1.2.2) 0]
    simp only [fldP, map_zero]
  rw [fldA_eq, h1, add_zero]
  exact congrArg (cvT X.N).symm (h.exists_constOp.choose_spec 0 w y)

theorem fam_zero : h.fam 0 = X.center := by rw [fam, map_zero, add_zero]

theorem continuous_fam : Continuous h.fam := continuous_const.add (h.famOp 0).continuous

/-- The family of parameters `φ(e(q) - e(q₀))`. -/
def famQ (q : Q) : X.Sp 0 := h.fam (X.L.emb q - X.L.emb q₀)

theorem famQ_eq (q : Q) : h.famQ q = X.center + h.famOp 0 (X.L.emb q - X.L.emb q₀) := rfl

theorem famQ_center : h.famQ q₀ = X.center := by rw [famQ, sub_self, h.fam_zero]

theorem mapOf_famQ (q : Q) (y : X.Srf.S) : mapOf δ X.𝓕.𝔅 X.L X.hB (h.famQ q).1.2.2 y = (r, X.L.emb q) := by
  rw [famQ, h.mapOf_fam, add_sub_cancel]

theorem continuous_famQ : Continuous h.famQ := h.continuous_fam.comp (X.L.embedding.continuous.sub continuous_const)

theorem injective_famQ : Injective h.famQ := fun q q' hq => by
  obtain ⟨y⟩ := h.conn.toNonempty
  have h1 := h.mapOf_famQ q y
  rw [hq, h.mapOf_famQ] at h1
  exact X.L.embedding.injective (congrArg Prod.snd h1).symm

theorem level_const {p : X.Sp 0} {a : ℝ} (hm : ∀ y, (mapOf δ X.𝓕.𝔅 X.L X.hB p.1.2.2 y).1 = a) (i : Fin (X.B.top + 1)) : X.level p i = a := by
  have h0 : ((X.A.Υ i).card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 (X.A.nonempty i))
  rw [level, anchorLevel, Finset.sum_congr rfl fun x _ => hm x, Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ h0]

theorem lam_eq (i : Fin (X.B.top + 1)) : X.lam i = r := h.level_const (p := X.center) (fun y => congrArg Prod.fst (h.mapOf_center y)) i

/-- **The parameters `φ(e(q) - e(q₀))` lie in the chart** for `q` near `q₀`. -/
theorem eventually_famQ_mem : ∀ᶠ q in 𝓝 q₀, h.famQ q ∈ X.O := by
  have hq := h.continuous_famQ
  have hq0 := h.famQ_center
  have hO := ChartData.mem_O_iff.1 X.center_mem
  obtain ⟨W, hW, hWe⟩ := (isRelOpen_tgtDom X.hβ X.𝓕.𝔅 X.R X.hB).2
  have e1 : ∀ᶠ c in 𝓝 q₀, h.famQ c ∈ X.U := hq.continuousAt.eventually (X.isOpen_U.mem_nhds (by rw [hq0]; exact hO.1.1))
  have e2 : ∀ᶠ c in 𝓝 q₀, (h.famQ c).1 ∈ W := (continuous_fst.comp hq).continuousAt.eventually (hW.mem_nhds (by
    change (h.famQ q₀).1 ∈ W
    rw [hq0]; exact (hWe ▸ hO.1.2.1).1))
  filter_upwards [e1, e2] with c h1 h2
  have htop := h.isEmpty_top
  have hr : ∀ m, (h.famQ c).1.1 m = 0 := fun m => htop.elim m
  have ha : (h.famQ c).1.2.1 = 0 := congrArg (fun p : X.Sp 0 => p.1.2.1) (h.eq_param (h.famQ c))
  have hpts : ∀ z, z ∉ X.K.pts := fun z hz => by
    have h3 : z ∈ X.P := by rw [← X.pts_eq]; exact hz
    rw [h.pts] at h3; exact h3
  have hdom : (h.famQ c).1 ∈ tgtDom X.hβ X.𝓕.𝔅 X.R X.hB := by
    rw [hWe]; exact ⟨h2, fun m => htop.elim m⟩
  have h3 : (h.famQ c).1.2.2 ∈ X.K.dom X.L X.hB := fun z hz => absurd hz (hpts z)
  have hsat : X.K.Sat X.L X.hB (h.famQ c).1.2.2 := fun z hz => absurd hz (hpts z)
  have hgl : (h.famQ c).1 ∈ glueDom X.hB := mem_glueDom_of_tauDom hdom.1.1
  refine ChartData.mem_O_iff.2 ⟨⟨h1, hdom, h3, ?_, Constraints.kap_eq_of_sat h3 hsat⟩, funext fun i => ?_⟩
  · have htau : tau X.hβ X.𝓕.𝔅 X.L X.hB (h.famQ c).1 = (h.famQ c).1 := tau_zero (fun z => hr (ifaceIdx X.hB z)) ha
    refine tgt_eq_self (hk := X.𝓕.agrees_parO (h.famQ c)) hdom.1 htau ?_
    intro y hy hy'
    have hoff : OffGlued X.𝓕.𝔅 (h.famQ c).1 y := fun j hj => (hj (pairGl_eq_zero hr ha j)).elim
    have h8 : glueAt X.β X.𝓕.𝔅 X.L (X.𝓕.agrees_parO (h.famQ c)) (h.famQ c).1 y = mapOf δ X.𝓕.𝔅 X.L X.hB (h.famQ c).1.2.2 y := ChartData.glueAt_eq_mapOf (X := X) hgl hr (X.𝓕.agrees_parO (h.famQ c)) hoff hy'
    rw [h8, h.mapOf_famQ]
    exact mem_range_self _
  · rw [h.lam_eq, h.level_const fun y => congrArg Prod.fst (h.mapOf_famQ c y)]

/-! ## 3. The holomorphic buildings near the centre -/

/-- A parameter in the chart with a constant map is a member of the family. -/
theorem eq_famQ {p : X.Sp 0} (hp : p ∈ X.O) {a : ℝ} {q : Q} (hm : ∀ y, mapOf δ X.𝓕.𝔅 X.L X.hB p.1.2.2 y = (a, X.L.emb q)) : a = r ∧ p = h.famQ q := by
  have h1 : a = r := (h.level_const (fun y => congrArg Prod.fst (hm y)) 0).symm.trans ((congrFun (level_eq hp) 0).trans (h.lam_eq 0))
  exact ⟨h1, h.ext_param fun y => by rw [hm, h.mapOf_famQ, h1]⟩

theorem isHolomorphic_constB (a : ℝ) (q : Q) : (h.constB a q).IsHolomorphic := fun x _ _ v => by
  have h1 : ((NodedSurface.sigma X.Y).tmap (fun _ => a) (fun _ => q) x : E2 →L[ℝ] ℝ × E) = 0 := by
    have h2 : (NodedSurface.sigma X.Y).d (fun _ => a) x = 0 := mfderiv_const
    have h3 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) (fun _ : (NodedSurface.sigma X.Y).S => q) x = 0 := mfderiv_const
    exact (congrArg₂ (fun (A : E2 →L[ℝ] ℝ) (B : E2 →L[ℝ] E) => A.prod B) h2 h3).trans rfl
  change ((NodedSurface.sigma X.Y).tmap (fun _ => a) (fun _ => q) x : E2 →L[ℝ] ℝ × E) _ = J.Jtilde q (((NodedSurface.sigma X.Y).tmap (fun _ => a) (fun _ => q) x : E2 →L[ℝ] ℝ × E) v)
  rw [h1]
  exact (map_zero (J.Jtilde q)).symm

/-- **A holomorphic building of the chart with area `0`** belongs to the family. -/
theorem exists_eq_famQ [CompactSpace Q] {p : X.Sp 0} (hp : p ∈ X.O) (hol : (glued p hp).IsHolomorphic) (h0 : (glued p hp).inv.1.1 = 0) : ∃ q, p = h.famQ q := by
  obtain ⟨e, he⟩ := h.exists_domIso hp
  have := h.conn
  have hc : ConnectedSpace (glued p hp).dom.S := e.φ.surjective.connectedSpace e.φ.continuous
  have hN : (glued p hp).dom.nodalPts = ∅ := by
    have h1 : (glued p hp).dom.nodes = ∅ := by rw [← e.nodes]; exact (congrArg (Sym2.map e.φ '' ·) h.nodes).trans (image_empty _)
    rw [NodedSurface.nodalPts, h1]; simp
  have hP : (glued p hp).data.punct = ∅ := eq_empty_iff_forall_notMem.2 fun z hz => by
    obtain ⟨y, hy, rfl⟩ := exists_pr p z
    exact h.notMem_punct y ((glueBuilding_mem_punct (mem_glueDom hp) hy).1 hz)
  obtain ⟨y₀⟩ := h.conn.toNonempty
  have h1 : ∀ y, mapOf δ X.𝓕.𝔅 X.L X.hB p.1.2.2 y = ((glued p hp).data.a (pr p y), X.L.emb ((glued p hp).data.u (pr p y))) := fun y => by
    rw [← h.glueMap_pr p y]
    refine Prod.ext rfl ?_
    obtain ⟨q, hq⟩ := mem_range hp (pr p y) (by rw [show (glueBuilding X.β X.𝓕.𝔅 X.L (X.𝓕.agrees_parO p) p.1).punct = ∅ from hP]; exact notMem_empty _)
    exact hq.symm.trans (congrArg X.L.emb (glueQ_eq _ hq.symm).symm)
  refine ⟨(glued p hp).data.u (pr p y₀), (h.eq_famQ hp (a := (glued p hp).data.a (pr p y₀)) fun y => ?_).2⟩
  have h2 := hol.eq_const hP hN h0 (pr p y) (pr p y₀)
  rw [h1, h2.1, h2.2]

/-- **The solutions near the centre are the constant maps**: near the centre of a full chart a parameter gives a holomorphic building exactly if it is a member of the family. -/
theorem eventually_isHolomorphic_iff [CompactSpace Q] (hX : X.IsFull) : ∀ᶠ p in 𝓝 X.center, ∀ hp : p ∈ X.O, ((glued p hp).IsHolomorphic ↔ ∃ q, p = h.famQ q) := by
  let _ := orbitTop (buildingsData δ).compatible (buildingsData δ).cover
  obtain ⟨𝒰, h1, h2, h3⟩ := _root_.mem_nhds_iff.1 (eventually_profile (δ := δ) (bld X.hB, none))
  filter_upwards [hX.eventually_class_mem h2 h3] with p hp' hp
  constructor
  · intro hol
    refine h.exists_eq_famQ hp hol ?_
    have h4 : (glued p hp).inv = (bld X.hB).inv := (h1 (hp' hp) (glued p hp, none) rfl).2.1
    have : Nonempty X.Srf.S := h.conn.toNonempty
    rw [h4]
    change (NodedSurface.sigma X.Y).surfaceIntegral (univ.indicator (pullOm H.om X.B.u)) = 0
    rw [h.u]; exact area_const_zero q₀ _
  · rintro ⟨q, rfl⟩
    obtain ⟨Φ, -⟩ := h.exists_iso_const hp (h.mapOf_famQ q)
    exact (Iso.isHolomorphic_iff Φ).1 (h.isHolomorphic_constB r q)

end ChartData.IsConstCentre

/-! ## 4. The space of the constant spheres -/

namespace Building

open ChartData

/-- The constant spheres with different values are not isomorphic. -/
theorem eq_of_iso_constSphere {P : Set S2} (hP : P.ncard = 3) {q q' : Q} (f : Building.Iso (constSphere (H := H) q hP (δ.δ 0).δ) (constSphere q' hP (δ.δ 0).δ)) : q = q' :=
  (f.comm_u (sp () zeroS) (by
    rintro ((hz | ⟨z', hz⟩) | (hz | ⟨z', hz⟩))
    · exact hz
    · exact constData_iface q _ _ hz
    · exact hz
    · exact constData_iface q _ _ hz)).symm

/-- The glued building over a member of the family is the constant sphere. -/
theorem exists_iso_famQ {X : ChartData δ} {r : ℝ} {q₀ : Q} (h : X.IsConstCentre r q₀) {P : Set S2} (hP : P.ncard = 3) (f : Building.Iso (constSphere (H := H) q₀ hP (δ.δ 0).δ) (bld X.hB)) {q : Q} (hq : h.famQ q ∈ X.O) :
    Nonempty (Building.Iso (constSphere (H := H) q hP (δ.δ 0).δ) (glued (h.famQ q) hq)) := by
  obtain ⟨Φ, -⟩ := h.exists_iso_const hq (h.mapOf_famQ q)
  let g : Building.Iso (constSphere (H := H) q hP (δ.δ 0).δ) (h.constB r q) :=
    { φ := f.φ, neg := f.neg, mark := f.mark, pos := f.pos, floor := f.floor, angle := f.angle, comm_u := fun _ _ => rfl, comm_a := ⟨fun _ => r, fun _ _ => (zero_add r).symm⟩ }
  exact ⟨g.trans Φ⟩

variable [CompactSpace Q] {P : Set S2} (hP : P.ncard = 3)


/-- A full chart at a constant sphere. -/
theorem exists_fullChart_constSphere (q₀ : Q) : ∃ (X : ChartData δ) (_ : X.IsFull) (r : ℝ) (_ : X.IsConstCentre r q₀), Nonempty (Building.Iso (constSphere (H := H) q₀ hP (δ.δ 0).δ) (bld X.hB)) := by
  obtain ⟨X, hX, ⟨e⟩, -, -⟩ := Building.exists_full_chartData_area δ (constSphere (H := H) q₀ hP (δ.δ 0).δ)
  obtain ⟨r, hr⟩ := X.isConstCentre_of_iso q₀ hP e.symm
  exact ⟨X, hX, r, hr, ⟨e.symm⟩⟩

variable (δ) in
/-- The class of the constant sphere with the value `q`. -/
def constClass (q : Q) : BldSpace δ := buildingClass δ (constSphere (H := H) q hP (δ.δ 0).δ)

theorem injective_constClass : Injective (constClass δ hP) := fun q q' h => by
  obtain ⟨f⟩ := (buildingClass_eq_iff none).1 h
  exact eq_of_iso_constSphere hP f

theorem continuous_constClass : Continuous (constClass δ hP) := continuous_iff_continuousAt.2 fun q₀ => by
  obtain ⟨X, hX, r, hr, ⟨f⟩⟩ := exists_fullChart_constSphere (δ := δ) hP q₀
  refine tendsto_nhds.2 fun 𝒰 h𝒰 hq => ?_
  have h1 : buildingClass δ (bld X.hB) ∈ 𝒰 := by
    rwa [show buildingClass δ (bld X.hB) = constClass δ hP q₀ from ((buildingClass_eq_iff none).2 ⟨f⟩).symm]
  have h2 := hX.eventually_class_mem h𝒰 h1
  rw [← hr.famQ_center] at h2
  filter_upwards [hr.continuous_famQ.continuousAt.eventually h2, hr.eventually_famQ_mem] with q h3 h4
  obtain ⟨Φ⟩ := exists_iso_famQ hr hP f h4
  change constClass δ hP q ∈ 𝒰
  rw [show constClass δ hP q = buildingClass δ (glued (hr.famQ q) h4) from (buildingClass_eq_iff none).2 ⟨Φ⟩]
  exact h3 h4

/-- **The constant spheres near a constant sphere are all solutions**: each constant sphere has a neighbourhood in which the holomorphic buildings are the constant spheres. -/
theorem exists_open_constClass (q₀ : Q) : ∃ M : Set (BldSpace δ), IsOpen M ∧ constClass δ hP q₀ ∈ M ∧ ∀ α : Building H 3 (δ.δ 0).δ, buildingClass δ α ∈ M → (α.IsHolomorphic ↔ buildingClass δ α ∈ range (constClass δ hP)) := by
  obtain ⟨X, hX, r, hr, ⟨f⟩⟩ := exists_fullChart_constSphere (δ := δ) hP q₀
  obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff_ball.1 (hr.eventually_isHolomorphic_iff hX)
  obtain ⟨M, hM, h2, h3⟩ := ChartData.exists_nhds_ball hX hε
  obtain ⟨Φ₀, -⟩ := X.exists_isoCenter
  refine ⟨M, hM, ?_, fun α hα => ?_⟩
  · rwa [show constClass δ hP q₀ = buildingClass δ (glued X.center X.center_mem) from (buildingClass_eq_iff none).2 ⟨f.trans Φ₀⟩]
  · obtain ⟨p, hp, hpb, ⟨Φ⟩⟩ := h3 α hα
    constructor
    · intro hol
      obtain ⟨q, rfl⟩ := (h1 p hpb hp).1 ((Iso.isHolomorphic_iff Φ).1 hol)
      obtain ⟨Ψ⟩ := exists_iso_famQ hr hP f hp
      exact ⟨q, (buildingClass_eq_iff none).2 ⟨Ψ.trans Φ.symm⟩⟩
    · rintro ⟨q, hq⟩
      obtain ⟨Ψ⟩ := (buildingClass_eq_iff none).1 hq
      exact (Iso.isHolomorphic_iff Ψ).1 (isHolomorphic_constSphere q hP δ)

/-- **The values of the constant spheres embed `Q` as a closed set** in the space of stable buildings. -/
theorem isClosedEmbedding_constClass : IsClosedEmbedding (constClass δ hP) := by
  have : T2Space (BldSpace δ) := inferInstance
  exact (continuous_constClass hP).isClosedEmbedding (injective_constClass hP)

/-- **The constant spheres are an open and closed part of the space of solutions of `∂̄_J̃ = 0`**, homeomorphic to `Q` by the value. -/
theorem exists_isOpen_solutionSet_eq : ∃ M : Set (BldSpace δ), IsOpen M ∧ (dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions).solutionSet ∩ M = range (constClass δ hP) := by
  choose M h1 h2 h3 using exists_open_constClass (δ := δ) (H := H) hP
  have key : ∀ (α : Building H 3 (δ.δ 0).δ), buildingClass δ α ∈ (dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions).solutionSet ↔ α.IsHolomorphic := fun α =>
    mem_solutionSet_dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions (α, none)
  refine ⟨⋃ q, M q, isOpen_iUnion h1, Subset.antisymm ?_ ?_⟩
  · rintro z ⟨hz, hM⟩
    obtain ⟨q, hq⟩ := mem_iUnion.1 hM
    obtain ⟨⟨α, m⟩, rfl⟩ := Quotient.exists_rep z
    have e : buildingClass δ α = (buildings δ).π (α, m) := (buildingClass_eq_iff m).2 ⟨Iso.refl _⟩
    change (buildings δ).π (α, m) ∈ _ at hz hq ⊢
    rw [← e] at hz hq ⊢
    exact (h3 q α hq).1 ((key α).1 hz)
  · rintro _ ⟨q, rfl⟩
    exact ⟨(key _).2 (isHolomorphic_constSphere q hP δ), mem_iUnion.2 ⟨q, h2 q⟩⟩

end Building

end SFT
