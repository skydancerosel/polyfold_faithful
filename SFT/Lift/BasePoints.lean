import SFT.Lift.DecoratedBuildings
import SFT.Lift.SystemIso

/-!
# The choice of the base points on the orbits

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 15. The asymptotic markers are sent to a chosen point `bp P` of every periodic orbit `P`. For another choice `bp'` there
are numbers `s P` with `γ(t + s P) = bp' P` if `γ(t) = bp P`. If all rays at positive punctures are rotated by `-s P/κ` and all rays at negative punctures by `s P/κ`, the markers for `bp` become markers for `bp'`.

* `IsShift bp bp' s`, `exists_isShift`. `Building.baseShift`: the bijection `DecoClass bp α → DecoClass bp' α`; it commutes with isomorphisms (`baseShift_mapIso`) and with the transports along a chart (`baseShift_transport`).
* **`exists_decorated_iso`**: the categories of the decorated buildings for `bp` and for `bp'` are isomorphic over the category of buildings. The isomorphism is a homeomorphism of the orbit spaces, and it carries
  the uniformizers `p ↦ (Ψ(p), T_p d)` to the uniformizers `p ↦ (Ψ(p), T_p d')`. So the polyfold of the decorated buildings does not depend on the base points up to an isomorphism.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT

open BuildingDisks NodedSurface ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}

/-! ## 1. Shifts of the base points -/

/-- `s P` is the time from `bp P` to `bp' P` along the orbit `P`. -/
def IsShift (bp bp' : orbits H → Q) (s : orbits H → ℝ) : Prop := ∀ P : orbits H, ∀ γ ∈ P.1.reps, ∀ t : S¹, bp P = γ.1 t ↔ bp' P = γ.1 (t + (s P : S¹))

theorem IsShift.symm {bp bp' : orbits H → Q} {s : orbits H → ℝ} (h : IsShift bp bp' s) : IsShift bp' bp (-s) := fun P γ hγ t => by
  have h1 := h P γ hγ (t + ((-s) P : S¹))
  rw [add_assoc, ← AddCircle.coe_add, Pi.neg_apply, neg_add_cancel, AddCircle.coe_zero, add_zero] at h1
  exact h1.symm

/-- **For base points on the orbits there are shifts.** -/
theorem exists_isShift {bp bp' : orbits H → Q} (hbp : IsBase H bp) (hbp' : IsBase H bp') : ∃ s, IsShift bp bp' s := by
  have h : ∀ P : orbits H, ∃ s : ℝ, ∀ γ ∈ P.1.reps, ∀ t : S¹, bp P = γ.1 t ↔ bp' P = γ.1 (t + (s : S¹)) := fun P => by
    obtain ⟨γ, hγ, t₀, h0⟩ := hbp P
    obtain ⟨γ', hγ', t₁, h1⟩ := hbp' P
    obtain ⟨c, hc⟩ := (P.1.mem_reps_iff hγ).1 hγ'
    obtain ⟨s, hs⟩ := QuotientAddGroup.mk_surjective (t₁ + c - t₀)
    have hs' : (s : S¹) = t₁ + c - t₀ := hs
    refine ⟨s, fun γ₂ hγ₂ t => ?_⟩
    obtain ⟨c₂, hc₂⟩ := (P.1.mem_reps_iff hγ).1 hγ₂
    rw [hc₂, hc₂, ← h0, ← h1, hc, γ.2.inj.eq_iff, γ.2.inj.eq_iff, hs']
    constructor
    · intro e; rw [e]; abel
    · intro e
      have h2 : t + (t₁ + c - t₀) + c₂ - (t₁ + c) = t + c₂ - t₀ := by abel
      rw [← e, sub_self] at h2
      exact (sub_eq_zero.1 h2.symm).symm
  choose s hs using h
  exact ⟨s, hs⟩

/-! ## 2. The rotation of the markers -/

namespace Building

variable {k : ℕ} {δ : OrbitsStar H → ℝ} {bp bp' : orbits H → Q} {α β : Building H k δ}

open scoped Classical in
/-- The angle of the rotation: `-s P/κ` at the positive and `s P/κ` at the negative punctures over `P`; `0` at the other points. -/
def shiftAngle (s : orbits H → ℝ) (α : Building H k δ) (x : α.dom.S) : ℝ :=
  match α.data.orbit x with
  | some P => (if x ∈ α.data.pos then -(s P / P.1.k) else s P / P.1.k)
  | none => 0

theorem shiftAngle_some (s : orbits H → ℝ) {x : α.dom.S} {P : orbits H} (h : α.data.orbit x = some P) [Decidable (x ∈ α.data.pos)] :
    shiftAngle s α x = if x ∈ α.data.pos then -(s P / P.1.k) else s P / P.1.k := by
  unfold shiftAngle; rw [h]; simp only; congr

theorem shiftAngle_neg (s : orbits H → ℝ) (x : α.dom.S) : shiftAngle (-s) α x = -shiftAngle s α x := by
  classical
  rcases h : α.data.orbit x with _ | P
  · unfold shiftAngle; rw [h]; simp
  · rw [shiftAngle_some _ h, shiftAngle_some _ h, Pi.neg_apply]
    split_ifs <;> ring

theorem rot_rot (X : NodedSurface) (x : X.S) (θ θ' : ℝ) (v : E2) : X.rot x θ (X.rot x θ' v) = X.rot x (θ + θ') v := by
  have h1 : X.j.J x (X.j.J x v) = -v := congrArg (fun T : E2 →L[ℝ] E2 => T v) (X.j.sq x)
  rw [NodedSurface.rot, NodedSurface.rot, NodedSurface.rot, mul_add, Real.cos_add, Real.sin_add, map_add, map_smul, map_smul, h1]
  module

variable [T2Space Q] (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) (hδ' : ∀ o, δ o < 2 * Real.pi)

include hk hδ hδ' in
theorem shift_ne {x : α.dom.S} (hx : α.IsFree x) {v : E2} (hv : v ≠ 0) (θ : ℝ) : α.dom.rot x θ v ≠ 0 := by
  obtain ⟨P, hP⟩ := α.exists_orbit_of_isFree hx
  obtain ⟨φ, hφ, -⟩ := exists_dirForm hk hδ hδ' hx hP
  exact fun h => hφ.rot_ne hv one_pos θ (by rw [h, smul_zero])

include hk hδ hδ' in
/-- **The rotated ray has the limit `bp' P` if the ray has the limit `bp P`.** -/
theorem isDirLimit_shift {s : orbits H → ℝ} (hs : IsShift bp bp' s) {x : α.dom.S} (hx : α.IsFree x) {P : orbits H} (hP : α.data.orbit x = some P) {v : E2} (hv : v ≠ 0)
    (h : α.dom.IsDirLimit α.data.u x v (bp P)) : α.dom.IsDirLimit α.data.u x (α.dom.rot x (shiftAngle s α x) v) (bp' P) := by
  classical
  obtain ⟨φ, hφ, γ, hγ, ε, h1, h2, h3⟩ := exists_dirForm hk hδ hδ' hx hP
  have h4 := hφ.dir_rot hv one_pos (shiftAngle s α x)
  rw [one_smul] at h4
  refine (h3 _ (shift_ne hk hδ hδ' hx hv _) _).2 ?_
  rw [h4]
  have h5 := (hs P γ hγ _).1 ((h3 v hv _).1 h)
  refine h5.trans (congrArg γ.1 ?_)
  have hκ0 : (P.1.k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := P.1.one_le; omega)
  have h6 : shiftAngle s α x = -((ε : ℤ) : ℝ) * (s P / P.1.k) := by
    rw [shiftAngle_some s hP]
    rcases hx with hx | hx
    · rw [if_pos hx, h1 hx]; simp
    · have hx' : x ∉ α.data.pos := fun h => Set.disjoint_left.1 α.isBuilding.isShape.neg_pos hx h
      rw [if_neg hx', h2 hx]; simp
  have h7 : P.1.k • ((ε : ℤ) • ((shiftAngle s α x : ℝ) : S¹)) = -((s P : ℝ) : S¹) := by
    rw [← AddCircle.coe_zsmul, ← AddCircle.coe_nsmul, ← AddCircle.coe_neg]
    refine congrArg _ ?_
    have h8 : ((ε : ℤ) : ℝ) * ((ε : ℤ) : ℝ) = 1 := by rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
    rw [zsmul_eq_mul, nsmul_eq_mul, h6]
    field_simp
    linear_combination (-(s P)) * h8
  rw [smul_sub, smul_sub, h7, sub_neg_eq_add]

open scoped Classical in
/-- The decoration for `bp'` with the rotated rays. -/
def NumDeco.shift {s : orbits H → ℝ} (hs : IsShift bp bp' s) (d : NumDeco bp α) : NumDeco bp' α where
  N := d.N
  P := d.P
  M := d.M
  nodupN := d.nodupN
  nodupP := d.nodupP
  nodupM := d.nodupM
  memN := d.memN
  memP := d.memP
  memM := d.memM
  ray x := if α.IsFree x then α.dom.rot x (shiftAngle s α x) (d.ray x) else d.ray x
  ray_ne x := by
    split_ifs with h
    · exact shift_ne hk hδ hδ' h (d.ray_ne x) _
    · exact d.ray_ne x
  lim x hx P hP := by
    rw [if_pos (show α.IsFree x from hx)]
    exact isDirLimit_shift hk hδ hδ' hs hx hP (d.ray_ne x) (d.lim x hx P hP)

theorem NumDeco.shift_ray {s : orbits H → ℝ} (hs : IsShift bp bp' s) (d : NumDeco bp α) {x : α.dom.S} (hx : α.IsFree x) :
    (d.shift hk hδ hδ' hs).ray x = α.dom.rot x (shiftAngle s α x) (d.ray x) := if_pos hx

theorem rot_smul_comm (X : NodedSurface) (x : X.S) (θ r : ℝ) (v : E2) : X.rot x θ (r • v) = r • X.rot x θ v := (X.rotL x θ).map_smul r v

/-- The rotation on the classes of decorations. -/
def shiftFun {s : orbits H → ℝ} (hs : IsShift bp bp' s) : DecoClass bp α → DecoClass bp' α := Quotient.lift (fun d => (d.shift hk hδ hδ' hs).cls) fun d e h =>
  NumDeco.cls_eq_iff.2 ⟨h.1, h.2.1, h.2.2.1, fun x hx => by
    obtain ⟨r, hr, e⟩ := h.2.2.2 x hx
    exact ⟨r, hr, by rw [NumDeco.shift_ray _ _ _ _ _ hx, NumDeco.shift_ray _ _ _ _ _ hx, e, rot_smul_comm]⟩⟩

theorem shiftFun_shiftFun {s : orbits H → ℝ} (hs : IsShift bp bp' s) {s' : orbits H → ℝ} (hs' : IsShift bp' bp s') (e : s' = -s) (c : DecoClass bp α) : shiftFun hk hδ hδ' hs' (shiftFun hk hδ hδ' hs c) = c := by
  obtain ⟨d, rfl⟩ := c.exists_rep
  refine NumDeco.cls_eq_iff.2 ⟨rfl, rfl, rfl, fun x hx => ⟨1, one_pos, ?_⟩⟩
  rw [NumDeco.shift_ray _ _ _ _ _ hx, NumDeco.shift_ray _ _ _ _ _ hx, rot_rot, e, shiftAngle_neg, neg_add_cancel, one_smul, NodedSurface.rot]
  simp

/-- **The change of the base points** as a bijection of the classes of decorations. -/
def baseShift {s : orbits H → ℝ} (hs : IsShift bp bp' s) (α : Building H k δ) : DecoClass bp α ≃ DecoClass bp' α where
  toFun := shiftFun hk hδ hδ' hs
  invFun := shiftFun hk hδ hδ' hs.symm
  left_inv := shiftFun_shiftFun hk hδ hδ' hs hs.symm rfl
  right_inv := shiftFun_shiftFun hk hδ hδ' hs.symm hs (neg_neg s).symm

/-- The change of the base points commutes with maps of decorations whose linear parts commute with the rotations. -/
theorem baseShift_map {s : orbits H → ℝ} (hs : IsShift bp bp' s) (F : DecoMap bp α β) (F' : DecoMap bp' α β) (h1 : F'.f = F.f) (h2 : F'.L = F.L)
    (h3 : ∀ x, α.IsFree x → ∀ θ v, F.L x (α.dom.rot x θ v) = β.dom.rot (F.f x) θ (F.L x v)) (c : DecoClass bp α) : baseShift hk hδ hδ' hs β (F.map c) = F'.map (baseShift hk hδ hδ' hs α c) := by
  classical
  obtain ⟨d, rfl⟩ := c.exists_rep
  obtain ⟨d', hd⟩ := F.exists_rel d
  rw [F.map_mk_iff.2 hd]
  refine Eq.symm ((F'.map_mk_iff (d := d.shift hk hδ hδ' hs) (d' := d'.shift hk hδ hδ' hs)).2 ⟨by rw [h1]; exact hd.1, by rw [h1]; exact hd.2.1, by rw [h1]; exact hd.2.2.1, fun x hx => ?_⟩)
  obtain ⟨r, hr, e⟩ := hd.2.2.2 x hx
  refine ⟨r, hr, ?_⟩
  obtain ⟨P, hP⟩ := α.exists_orbit_of_isFree hx
  have h4 : shiftAngle s β (F.f x) = shiftAngle s α x := by
    rw [shiftAngle_some s hP, shiftAngle_some s ((F.orbit x hx).trans hP)]
    have h5 : F.f x ∈ β.data.pos ↔ x ∈ α.data.pos := by
      rw [← F.pos]
      exact ⟨fun ⟨y, hy, e⟩ => F.injFree (Or.inl hy) hx e ▸ hy, mem_image_of_mem _⟩
    simp only [h5]
  rw [h1, h2, NumDeco.shift_ray _ _ _ _ _ (F.isFree hx), NumDeco.shift_ray _ _ _ _ _ hx, h3 x hx, h4, e, rot_smul_comm]

/-- **The change of the base points commutes with isomorphisms.** -/
theorem baseShift_mapIso {s : orbits H → ℝ} (hs : IsShift bp bp' s) (f : Iso α β) (c : DecoClass bp α) :
    baseShift hk hδ hδ' hs β (DecoClass.mapIso hk hδ hδ' f c) = DecoClass.mapIso hk hδ hδ' f (baseShift hk hδ hδ' hs α c) :=
  baseShift_map hk hδ hδ' hs _ _ rfl rfl (fun x _ θ v => f.φ.D_rot x θ v) c

end Building

/-! ## 3. The transports and the categories of the decorated buildings -/

variable {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J} [CompactSpace Q] {bp bp' : orbits H → Q}

/-- The derivative of the projection commutes with the rotations at the free punctures. -/
theorem ChartData.prD_rot {X : ChartData δ} (p : X.Sp 0) (hp : p ∈ X.O) {y : (NodedSurface.sigma X.Y).S} (hy : y ∈ X.B.neg ∪ X.B.pos) (θ : ℝ) (v : E2) :
    prD p y ((NodedSurface.sigma X.Y).rot y θ v) = (glued p hp).dom.rot (pr p y) θ (prD p y v) := by
  change prD p y (_ + _) = _
  rw [map_add, map_smul, map_smul]
  have h1 : ((X.𝓕.S.G y.1).𝔡.j (X.𝓕.parO p y.1).1.2).J y.2 = (X.Y y.1).j.J y.2 := by
    have hh := X.𝓕.𝔅.free_hol y hy
    exact X.𝓕.free_agrees y hy y.1 y.2 ⟨0, mem_closedBall_self zero_le_one, by rw [← hh.2.1]; exact (X.𝓕.𝔅.free y hy).left_inv hh.1⟩ _ ((X.𝓕.T.F y.1).v_mem (X.𝓕.parO p y.1))
  have h2 := MultiDisks.D_J (X.𝓕.agrees_parO p) (free_mem_dom p (free_sub hy)) v
  refine congrArg (fun w => Real.cos (2 * Real.pi * θ) • prD p y v + Real.sin (2 * Real.pi * θ) • w) (Eq.trans ?_ h2)
  exact congrArg (fun T : E2 →L[ℝ] E2 => prD p y (T v)) h1.symm

/-- **The change of the base points commutes with the transports along a chart.** -/
theorem baseShift_transport {s : orbits H → ℝ} (hs : IsShift bp bp' s) {X : ChartData δ} {p : X.Sp 0} (hp : p ∈ X.O) (c : Building.DecoClass bp (bld X.hB)) :
    Building.baseShift le_rfl (δ.δ 0).pos (δ.δ 0).lt hs _ (transport bp hp c) = transport bp' hp (Building.baseShift le_rfl (δ.δ 0).pos (δ.δ 0).lt hs _ c) := by
  refine Building.baseShift_map _ _ _ hs _ _ rfl rfl (fun x hx θ v => ?_) c
  have h1 : (NodedSurface.sigma X.Y).rot x (X.turn p x) ((NodedSurface.sigma X.Y).rot x θ v) = (NodedSurface.sigma X.Y).rot x θ ((NodedSurface.sigma X.Y).rot x (X.turn p x) v) := by
    rw [Building.rot_rot, Building.rot_rot, add_comm]
  exact (congrArg (prD p x) h1).trans (prD_rot p hp (isFree_iff.1 hx) θ _)

/-- The change of the base points as a natural isomorphism. -/
def shiftIso {s : orbits H → ℝ} (hs : IsShift bp bp' s) : FiberIso (decoFunctor δ bp) (decoFunctor δ bp') where
  e a := Equiv.ulift.trans ((Building.baseShift le_rfl (δ.δ 0).pos (δ.δ 0).lt hs a.1).trans Equiv.ulift.symm)
  nat φ d := ULift.ext _ _ (Building.baseShift_mapIso _ _ _ hs φ.1.2.2 d.down)

section Transfer

variable {X : ChartData δ} {hX : X.IsFull} {s : orbits H → ℝ} (hs : IsShift bp bp' s)

/-- The change of the base points on the model of the fibres. -/
def chartShift (X : ChartData δ) : ChartSh bp X ≃ ChartSh bp' X := Equiv.ulift.trans ((Building.baseShift le_rfl (δ.δ 0).pos (δ.δ 0).lt hs _).trans Equiv.ulift.symm)

theorem chartShift_smulOf : ∀ (U : (buildings δ).Uniformizer) (h : U = X.uniformizer hX) (g : U.G) (d : ChartSh bp X), letI := decoActOf (bp := bp) U h; letI := decoActOf (bp := bp') U h
    chartShift hs X (g • d) = g • chartShift hs X d
  | _, rfl, g, d => ULift.ext _ _ (Building.baseShift_mapIso _ _ _ hs g.down d.down)

theorem chartShift_TOf : ∀ (U : (buildings δ).Uniformizer) (h : U = X.uniformizer hX) (x : U.O) (d : ChartSh bp X), decoTOf (bp := bp') U h x (chartShift hs X d) = (shiftIso (δ := δ) hs).e _ (decoTOf (bp := bp) U h x d)
  | _, rfl, x, d => ULift.ext _ _ (baseShift_transport hs x.down.2 d.down).symm

end Transfer

section Main

variable {𝒞 : ChartData δ → Prop} (𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞))

/-- The change of the base points as an isomorphism of the local systems. -/
def shiftSystemIso {s : orbits H → ℝ} (hs : IsShift bp bp' s) : SystemIso (decoSystem bp 𝒬) (decoSystem bp' 𝒬) (shiftIso hs) where
  σ Ψ := chartShift hs (chartOf 𝒬 Ψ)
  equivariant Ψ := chartShift_smulOf hs Ψ.1.toUniformizer (chartOf_spec 𝒬 Ψ)
  compat Ψ := chartShift_TOf hs Ψ.1.toUniformizer (chartOf_spec 𝒬 Ψ)

/-- **The polyfold of the decorated buildings does not depend on the choice of the base points on the orbits**, up to an isomorphism over the category of the buildings: there is a functor `F` from the pairs
`(α, d)`, `d ∈ DecoClass bp α`, to the pairs `(α, d')`, `d' ∈ DecoClass bp' α`, which is bijective on the objects and on the morphisms, is the identity on the first component, induces a homeomorphism of the
orbit spaces, and carries every uniformizer `p ↦ (Ψ(p), T_p d)` to a uniformizer `p ↦ (Ψ(p), T_p d')`, for a bijection `d ↦ d'` which preserves the stabilizers in the group of `Ψ`. -/
theorem exists_decorated_iso (hbp : IsBase H bp) (hbp' : IsBase H bp') : ∃ F : GroupoidFunctor (decorated bp 𝒬).toGroupoidStr (decorated bp' 𝒬).toGroupoidStr,
    Bijective F.obj ∧ Bijective F.mor ∧ (∀ e : (decoFunctor δ bp).EObj, (decoFunctor δ bp').proj.obj (F.obj e) = (decoFunctor δ bp).proj.obj e) ∧ IsHomeomorph F.orbitMap ∧
      ∀ Ψ : 𝒬.construction.Unif, ∃ σ : (decoSystem bp 𝒬).Sh Ψ ≃ (decoSystem bp' 𝒬).Sh Ψ,
        ∀ d, @MulAction.stabilizer Ψ.1.G _ _ ((decoSystem bp' 𝒬).act Ψ) (σ d) = @MulAction.stabilizer Ψ.1.G _ _ ((decoSystem bp 𝒬).act Ψ) d ∧
        ∀ x : Ψ.1.O, F.obj ((decoSystem bp 𝒬).pt Ψ d x) = (decoSystem bp' 𝒬).pt Ψ (σ d) x := by
  obtain ⟨s, hs⟩ := exists_isShift hbp hbp'
  let j := shiftSystemIso 𝒬 hs
  exact ⟨(shiftIso hs).functor, (shiftIso hs).bijective_obj, (shiftIso hs).bijective_mor, fun _ => rfl, j.isHomeomorph, fun Ψ => ⟨j.σ Ψ, fun d => ⟨j.stabilizer_eq Ψ d, fun x => j.functor_pt Ψ d x⟩⟩⟩

end Main

end SFT
