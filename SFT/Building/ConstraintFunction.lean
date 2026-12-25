import SFT.Building.MovingEquivariance
import SFT.Building.ComponentGerm
import SFT.Building.SplitFamily
import SFT.Building.MapEvaluation
import SFT.Building.BuildingGlue

/-!
# The constraint function `E(p, x)` (condition (T) of 9.2)

`p = (r, a_D, ũ, v)` are the parameters of the glued buildings and of the complex structures, `x = (x_z)` are points near the points `z ∈ Ξ`, in the charts at `z`.

* `ConstraintType.tgt`, `ConstraintType.eqn`: the target of the equation of a constraint, of dimension `2`, and the equation; `sat_iff_eqn`.
* `contDiffAt_glPar`: the gluing parameters `ã(p)` are smooth functions on every level, in the classical sense.
* `BuildingFamily.PSp`: the space of the parameters `p`. `conVal`: the glued map on a piece; `conMean`: the average of `a_w ∘ φ_x⁻¹` over the anchors of a floor.
* **`BuildingFamily.conFun`**: the function `E(p, x)`.
* **`eventually_conFun_eq`**: near the centre `E(p, x)` is given by the values of `ũ` at `x_z` and at the lifts `Φ_υ(ã(p), v, x)` of `φ_x⁻¹(υ)`. The shifts of the floors cancel, so
  `E` does not mention `r` except through `ã`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-! ## 1. The equation of a constraint -/

namespace ConstraintType

variable {N : ℕ} {φ : Q → RN N} {ℛ : RN N → RN N} (D : ConstraintType (E := E) φ ℛ)

/-- **The target of the equation of a constraint**, of dimension `2`: `ℝ × ℝ¹` for the second kind, `{0} × ℝ²` for the first kind. -/
def tgt : Submodule ℝ (ℝ × RN D.d) where
  carrier := {p | D.lev = none → p.1 = 0}
  add_mem' ha hb h := by
    change _ + _ = _
    rw [ha h, hb h, add_zero]
  zero_mem' _ := rfl
  smul_mem' r p hp h := by
    change r • p.1 = 0
    rw [hp h, smul_zero]

/-- The projection to the target. -/
def toTgt : (ℝ × RN D.d) →L[ℝ] D.tgt := LinearMap.toContinuousLinearMap
  { toFun := fun p => ⟨(D.lev.elim 0 (fun _ => 1) * p.1, p.2), fun h => by simp [h]⟩
    map_add' := fun p q => Subtype.ext (Prod.ext (mul_add _ _ _) rfl)
    map_smul' := fun r p => Subtype.ext (Prod.ext (mul_left_comm _ _ _) rfl) }

theorem toTgt_of_mem {p : ℝ × RN D.d} (hp : p ∈ D.tgt) : D.toTgt p = ⟨p, hp⟩ := Subtype.ext (Prod.ext (by
  change D.lev.elim 0 (fun _ => 1) * p.1 = p.1
  cases h : D.lev with
  | none => rw [hp h, mul_zero]
  | some r => exact one_mul _) rfl)

theorem finrank_tgt : Module.finrank ℝ D.tgt = 2 := by
  have hd := D.codim
  cases h : D.lev with
  | none =>
    rw [h] at hd
    let e : RN D.d ≃ₗ[ℝ] D.tgt :=
      { toFun := fun y => ⟨(0, y), fun _ => rfl⟩
        invFun := fun p => p.1.2
        map_add' := fun y y' => Subtype.ext (Prod.ext (add_zero _).symm rfl)
        map_smul' := fun r y => Subtype.ext (Prod.ext (mul_zero _).symm rfl)
        left_inv := fun _ => rfl
        right_inv := fun p => Subtype.ext (Prod.ext (p.2 h).symm rfl) }
    rw [← e.finrank_eq, finrank_euclideanSpace_fin, hd]; rfl
  | some r =>
    rw [h] at hd
    have h1 : D.tgt = ⊤ := eq_top_iff.2 fun p _ h' => by rw [h] at h'; cases h'
    rw [h1, finrank_top, Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self, hd]; rfl

/-- **The equation of the constraint** for the value `w`, with the level `l` of the floor. -/
def eqn (w : ℝ × RN N) (l : ℝ) : D.tgt := D.toTgt (D.dev w.1 l, D.C.pr (D.C.ψ w.2))

theorem dev_none (h : D.lev = none) (a l : ℝ) : D.dev a l = 0 := by rw [dev, h]; rfl

theorem dev_add (a l s : ℝ) : D.dev (a + s) (l + s) = D.dev a l := by
  unfold dev
  cases D.lev with
  | none => rfl
  | some r => simp only [Option.elim_some]; ring

theorem eqn_val (w : ℝ × RN N) (l : ℝ) : (D.eqn w l).1 = (D.dev w.1 l, D.C.pr (D.C.ψ w.2)) :=
  congrArg Subtype.val (D.toTgt_of_mem (p := (D.dev w.1 l, D.C.pr (D.C.ψ w.2))) fun h => D.dev_none h _ _)

theorem eqn_shift (w : ℝ × RN N) (l s : ℝ) : D.eqn (w.1 + s, w.2) (l + s) = D.eqn w l := by rw [eqn, eqn, dev_add]

/-- The constraint is satisfied if and only if the equation holds. -/
theorem sat_iff_eqn {w : ℝ × RN N} {l : ℝ} (hw : w.2 ∈ D.C.ψ.source) : D.Sat w l ↔ D.eqn w l = 0 := by
  rw [Sat, and_iff_right hw, ← Subtype.coe_inj, eqn_val, and_comm]
  exact (Prod.mk_eq_zero (x := D.dev w.1 l) (y := D.C.pr (D.C.ψ w.2))).symm

theorem contDiffAt_eqn {q : (ℝ × RN N) × ℝ} (hq : q.1.2 ∈ D.C.ψ.source) : ContDiffAt ℝ ∞ (fun q : (ℝ × RN N) × ℝ => D.eqn q.1 q.2) q := by
  have h1 : ContDiffAt ℝ ∞ (fun q : (ℝ × RN N) × ℝ => D.dev q.1.1 q.2) q :=
    (D.contDiff_dev.comp (g := fun q : ℝ × ℝ => D.dev q.1 q.2) (f := fun q : (ℝ × RN N) × ℝ => (q.1.1, q.2)) (by fun_prop)).contDiffAt
  have h2 : ContDiffAt ℝ ∞ (fun q : (ℝ × RN N) × ℝ => D.C.ψ q.1.2) q :=
    ((D.C.smooth _ hq).contDiffAt (D.C.ψ.open_source.mem_nhds hq)).comp q (f := fun q : (ℝ × RN N) × ℝ => q.1.2) (by fun_prop)
  exact D.toTgt.contDiff.contDiffAt.comp q (h1.prodMk (D.C.pr.contDiff.contDiffAt.comp q h2))

end ConstraintType

/-! ## 2. The gluing parameters on the levels -/

section Levels

variable {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {I : Type} [Finite I] {Y : I → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {δ : WeightSequence J}

variable (hB : B.IsBuilding 3 (δ.δ 0).δ)

variable (N) in
/-- The components of `(r, a, ũ)` on the levels. -/
theorem exists_gsp_parts (m : ℕ) : ∃ (R : (GSp δ hB N) m →L[ℝ] (Fin B.top → ℝ)) (A : (GSp δ hB N) m →L[ℝ] (FloorNode B → ℂ)) (V : (GSp δ hB N) m →L[ℝ] (ZSp δ hB N) m),
    ∀ x, (GSp δ hB N).toBase m x = (R x, A x, (ZSp δ hB N).toBase m (V x)) := by
  refine ⟨ContinuousLinearMap.fst ℝ _ _, (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _),
    (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _), fun x => ?_⟩
  have h1 := ScBanach.prod_toBase (ScBanach.const (Fin B.top → ℝ)) ((ScBanach.const (FloorNode B → ℂ)).prod (ZSp δ hB N)) m x
  have h2 := ScBanach.prod_toBase (ScBanach.const (FloorNode B → ℂ)) (ZSp δ hB N) m x.2
  refine h1.trans (Prod.ext (ScBanach.const_toBase _ m _) (h2.trans (Prod.ext (ScBanach.const_toBase _ m _) rfl)))

/-- **The gluing parameters are smooth functions on every level**, in the classical sense. -/
theorem contDiffAt_glPar (m : ℕ) {x : (GSp δ hB N) m} (hx : (GSp δ hB N).toBase m x ∈ glueOpen hB) (p : Sym2 (NodedSurface.sigma Y).S) :
    ContDiffAt ℝ ∞ (fun x : (GSp δ hB N) m => glPar ((GSp δ hB N).toBase m x) p) x := by
  obtain ⟨R, A, V, h⟩ := exists_gsp_parts N hB m
  by_cases h1 : ∃ z : IfacePair B, s(z.1.1, z.1.2) = p
  · obtain ⟨z, rfl⟩ := h1
    have := hB.fintypeFree
    obtain ⟨P, P', hP⟩ := exists_level_parts N δ hB m
    have e : (fun x : (GSp δ hB N) m => glPar ((GSp δ hB N).toBase m x) s(z.1.1, z.1.2)) =
        fun x => parGl (perOf B z.1.1) (R x (ifaceIdx hB z), (P (V x)).1 z) := funext fun x => by
      rw [glPar_iface, h x]
      exact congrArg (fun P : NPar B => parGl (perOf B z.1.1) (R x (ifaceIdx hB z), P.1 z)) (hP (V x)).1
    have hx' : (R x (ifaceIdx hB z), (P (V x)).1 z) ∈ parOpen (perOf B z.1.1) := by
      have h2 := hx.2.2 z
      rw [h x] at h2
      rw [← (hP (V x)).1]; exact h2
    rw [e]
    refine ((contDiffOn_parGl _).contDiffAt ((isOpen_parOpen _).mem_nhds hx')).comp x (f := fun x => (R x (ifaceIdx hB z), (P (V x)).1 z)) ?_
    have h3 : ContDiff ℝ ∞ fun n : NPar B => n.1 z := (contDiff_apply _ _ z).comp contDiff_fst
    exact (((contDiff_apply ℝ ℝ (ifaceIdx hB z)).comp R.contDiff).prodMk (h3.comp (P.contDiff.comp V.contDiff))).contDiffAt
  · by_cases h' : p ∈ (NodedSurface.sigma Y).nodes ∧ ∀ y ∈ p, y ∉ B.punct
    · have e : (fun x : (GSp δ hB N) m => glPar ((GSp δ hB N).toBase m x) p) = fun x => A x ⟨p, h'⟩ := funext fun x => by
        exact (glPar_node _ (⟨p, h'⟩ : FloorNode B)).trans (by rw [h x])
      rw [e]
      exact ((contDiff_apply ℝ ℂ (⟨p, h'⟩ : FloorNode B)).comp A.contDiff).contDiffAt
    · have e : (fun x : (GSp δ hB N) m => glPar ((GSp δ hB N).toBase m x) p) = fun _ => 0 := funext fun x => by rw [glPar, dif_neg h1, dif_neg h']
      rw [e]; exact contDiffAt_const

end Levels

/-! ## 3. The constraint function -/

section Function

variable {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {I : Type} [Fintype I] {Y : I → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {δ : WeightSequence J} {hB : B.IsBuilding 3 (δ.δ 0).δ} {P F₀ : Set (NodedSurface.sigma Y).S}

namespace BuildingFamily

/-- The parameters `v = (v_c)` of the complex structures. -/
abbrev DefPar (𝓕 : BuildingFamily B P F₀) : Type := ∀ c, (𝓕.S.G c).𝔡.E

variable (N hB) in
/-- **The space of the parameters `p = (r, a, ũ, v)`.** -/
abbrev PSp (𝓕 : BuildingFamily B P F₀) : ScBanach := (GSp δ hB N).prod (ScBanach.const 𝓕.DefPar)

variable (𝓕 : BuildingFamily B P F₀)

/-- **The parameter `(ã(p), v)`** of the family of surfaces, on the piece `c`. -/
def famPar (p : (𝓕.PSp N hB) 0) (c : I) : (𝓕.S.G c).Param := (fun e => glPar p.1 (Sym2.map (Sigma.mk c) e.1), p.2 c)

variable {A : Anchors B} {L : BaseLoops B N} {ℛ : RN N → RN N} (K : Constraints (E := E) 𝓕.𝔅 A L.emb ℛ)

open Classical in
/-- The coordinates of the marked points: `ξ_z` at `z ∈ Ξ`, the point itself at the other marked points. -/
def moveXi (ξ : K.pts → E2) (c : I) (i : (markedPieces B P c).marks) : E2 :=
  if h : (⟨c, i.1⟩ : (NodedSurface.sigma Y).S) ∈ K.pts then ξ ⟨_, h⟩ else movePtZero (markedPieces B P c) i

/-- The coordinates of `Ξ`. -/
def xiZero (z : K.pts) : E2 := chartAt (H := E2) (M := (Y z.1.1).S) z.1.2 z.1.2

/-- **The parameter `(ã(p), v, x)`** on the piece `c`. -/
def moveW (q : (𝓕.PSp N hB) 0 × (K.pts → E2)) (c : I) : MoveSpace (𝓕.T.F c) := (𝓕.famPar q.1 c, 𝓕.moveXi K q.2 c)

/-- The point `x_z`. -/
def conPt (ξ : K.pts → E2) (z : K.pts) : (Y z.1.1).S := (chartAt (H := E2) (M := (Y z.1.1).S) z.1.2).symm (ξ z)

/-- The parameter `(a, j(v), x)` on the piece `c`. -/
abbrev conTau (q : (𝓕.PSp N hB) 0 × (K.pts → E2)) (c : I) : DomainPar (𝓕.T.F c).𝒟 (markedPieces B P c).marks := moveTau (𝓕.T.F c) (𝓕.moveW K q c)

/-- **The glued map `w_p`** on the piece `c` of the glued surface. -/
def conVal (β : ℝ → ℝ) (q : (𝓕.PSp N hB) 0 × (K.pts → E2)) (c : I) : (𝓕.S.G c).𝒟.Glued (GluingProfile.exponential.par (𝓕.conTau K q c).1) → Tgt N :=
  vecGlue (𝓕.S.G c).𝒟 _ β fun y => shiftedMap 𝓕.𝔅 L q.1.1 ⟨c, y⟩

/-- **The average `(1/#Υ_i) Σ_{υ ∈ Υ_i} a_w(φ_x⁻¹(υ))`** on the floor `i`. -/
def conMean (β : ℝ → ℝ) (g : ∀ c, MovingGerm (𝓕.T.F c)) (q : (𝓕.PSp N hB) 0 × (K.pts → E2)) (i : Fin (B.top + 1)) : ℝ :=
  ((A.Υ i).card : ℝ)⁻¹ * ∑ υ ∈ A.Υ i, (𝓕.conVal K β q υ.1 ((g υ.1).inv (𝓕.conTau K q υ.1)
    ((𝓕.S.G υ.1).𝒟.proj ((𝓕.T.F υ.1).c .exponential ((g υ.1).μ (𝓕.conTau K q υ.1))) υ.2))).1

/-- **The constraint function** `E(p, x)`:
`E(p, x)_z = pr ψ_z(u_w(x_z))` for the first kind, `E(p, x)_z = (a_w(x_z) - (1/#Υ_i) Σ_υ a_w(φ_x⁻¹(υ)) - ā_z, pr ψ_z(u_w(x_z)))` for the second kind, `z` on the floor `i`. -/
def conFun (β : ℝ → ℝ) (g : ∀ c, MovingGerm (𝓕.T.F c)) (q : (𝓕.PSp N hB) 0 × (K.pts → E2)) (z : K.pts) : (K.type z.1).tgt :=
  (K.type z.1).eqn (𝓕.conVal K β q z.1.1 ((𝓕.S.G z.1.1).𝒟.proj _ (𝓕.conPt K q.2 z))) (𝓕.conMean K β g q (flo hB z.1))

/-! ## 4. The formula near the centre -/

variable {β : ℝ → ℝ} {g : ∀ c, MovingGerm (𝓕.T.F c)}

/-- The points off the discs at the nodal points. -/
theorem notMem_union {y : (NodedSurface.sigma Y).S} (h : ∀ x ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts, y ∉ (𝓕.𝔅.chart x).symm '' closedBall 0 1)
    (hB : B.IsBuilding 3 (δ.δ 0).δ) : y.2 ∉ (𝓕.S.G y.1).𝒟.union := fun hy => by
  obtain ⟨c, y⟩ := y
  obtain ⟨x, hx⟩ : ∃ x : nodalPts (Y c), y ∈ (𝓕.S.G c).𝒟.cdisk x 1 := mem_union.1 hy
  have hn : (⟨c, x.1⟩ : (NodedSurface.sigma Y).S) ∈ (NodedSurface.sigma Y).nodalPts := mem_nodalPts_sigma.2 x.2
  have hf : (⟨c, x.1⟩ : (NodedSurface.sigma Y).S) ∉ B.neg ∪ B.pos := fun h => Set.disjoint_left.1 hB.free_nodal (h.elim (fun h => Or.inl (Or.inl h)) Or.inr) hn
  refine h _ (Or.inr hn) ?_
  rw [chart_nodal' (𝔅 := 𝓕.𝔅) x hf, image_nodal, 𝓕.discs c]
  exact ⟨y, hx, rfl⟩

theorem con_notMem_union (hB : B.IsBuilding 3 (δ.δ 0).δ) (z : K.pts) : z.1.2 ∉ (𝓕.S.G z.1.1).𝒟.union :=
  𝓕.notMem_union (fun x hx => Set.disjoint_left.1 (K.core z.1 z.2 x hx) (K.self_mem z.2)) hB

theorem moveXi_zero (c : I) : 𝓕.moveXi K (𝓕.xiZero K) c = movePtZero (markedPieces B P c) := funext fun i => by
  unfold moveXi; split_ifs <;> rfl

theorem conPt_zero (z : K.pts) : 𝓕.conPt K (𝓕.xiZero K) z = z.1.2 := (chartAt (H := E2) (M := (Y z.1.1).S) z.1.2).left_inv (mem_chart_source E2 _)

variable (N hB) in
/-- The centre `p₀ = (0, 0, ũ₀, 0)`. -/
def pZero (v₀ : (ZSp δ hB N) 0) : (𝓕.PSp N hB) 0 := ((0, 0, v₀), 0)

theorem glPar_zero (v₀ : (ZSp δ hB N) 0) (e : Sym2 (NodedSurface.sigma Y).S) : glPar (((0 : Fin B.top → ℝ), (0 : FloorNode B → ℂ), v₀) : (GSp δ hB N) 0) e = 0 := by
  by_cases h : ∃ z : IfacePair B, s(z.1.1, z.1.2) = e
  · obtain ⟨z, rfl⟩ := h
    exact (glPar_iface_eq_zero_iff (mem_glueDom_zero (fun e => by simp) v₀) z).2 rfl
  · by_cases h' : e ∈ (NodedSurface.sigma Y).nodes ∧ ∀ y ∈ e, y ∉ B.punct
    · exact glPar_node _ (⟨e, h'⟩ : FloorNode B)
    · rw [glPar, dif_neg h, dif_neg h']

theorem famPar_zero (v₀ : (ZSp δ hB N) 0) (c : I) : 𝓕.famPar (𝓕.pZero N hB v₀) c = 0 := Prod.ext (funext fun _ => glPar_zero v₀ _) rfl

theorem moveW_zero (v₀ : (ZSp δ hB N) 0) (c : I) : 𝓕.moveW K (𝓕.pZero N hB v₀, 𝓕.xiZero K) c = moveZero (𝓕.T.F c) :=
  Prod.ext (𝓕.famPar_zero v₀ c) (𝓕.moveXi_zero K c)

variable (N hB) in
/-- The components of `p` on the levels. -/
theorem exists_psp_parts (m : ℕ) : ∃ (V : (𝓕.PSp N hB) m →L[ℝ] (ZSp δ hB N) m) (U : (𝓕.PSp N hB) m →L[ℝ] (GSp δ hB N) m) (D : (𝓕.PSp N hB) m →L[ℝ] 𝓕.DefPar),
    ∀ p, ((𝓕.PSp N hB).toBase m p).1.2.2 = (ZSp δ hB N).toBase m (V p) ∧ ((𝓕.PSp N hB).toBase m p).1 = (GSp δ hB N).toBase m (U p) ∧
      ((𝓕.PSp N hB).toBase m p).2 = D p := by
  obtain ⟨R, A, V, h⟩ := exists_gsp_parts N hB m
  refine ⟨V.comp (ContinuousLinearMap.fst ℝ _ _), ContinuousLinearMap.fst ℝ _ _, ContinuousLinearMap.snd ℝ _ _, fun p => ?_⟩
  have h1 := ScBanach.prod_toBase (GSp δ hB N) (ScBanach.const 𝓕.DefPar) m p
  have h2 : ((𝓕.PSp N hB).toBase m p).1 = (GSp δ hB N).toBase m p.1 := congrArg Prod.fst h1
  refine ⟨?_, h2, (congrArg Prod.snd h1).trans (ScBanach.const_toBase _ m _)⟩
  rw [h2, h p.1]; rfl

/-- The parameters `(ã(p), v, x)` are smooth functions on every level. -/
theorem contDiffAt_moveW [∀ c, Fintype (markedPieces B P c).marks] (m : ℕ) {q : (𝓕.PSp N hB) m × (K.pts → E2)} (hq : ((𝓕.PSp N hB).toBase m q.1).1 ∈ glueOpen hB) (c : I) :
    ContDiffAt ℝ ∞ (fun q : (𝓕.PSp N hB) m × (K.pts → E2) => 𝓕.moveW K ((𝓕.PSp N hB).toBase m q.1, q.2) c) q := by
  obtain ⟨V, U, D, h⟩ := 𝓕.exists_psp_parts N hB m
  have h1 : ContDiffAt ℝ ∞ (fun q : (𝓕.PSp N hB) m × (K.pts → E2) => fun e : (markedPieces B P c).X.nodes =>
      glPar ((𝓕.PSp N hB).toBase m q.1).1 (Sym2.map (Sigma.mk c) e.1)) q := contDiffAt_pi.2 fun e => by
    have e1 : (fun q : (𝓕.PSp N hB) m × (K.pts → E2) => glPar ((𝓕.PSp N hB).toBase m q.1).1 (Sym2.map (Sigma.mk c) e.1)) =
        fun q => glPar ((GSp δ hB N).toBase m (U q.1)) (Sym2.map (Sigma.mk c) e.1) := funext fun q => by rw [(h q.1).2.1]
    rw [e1]
    have h2 := contDiffAt_glPar hB m (x := U q.1) (by rw [← (h q.1).2.1]; exact hq) (Sym2.map (Sigma.mk c) e.1)
    exact h2.comp q (f := fun q : (𝓕.PSp N hB) m × (K.pts → E2) => U q.1) (U.contDiff.comp contDiff_fst).contDiffAt
  have h2 : ContDiffAt ℝ ∞ (fun q : (𝓕.PSp N hB) m × (K.pts → E2) => ((𝓕.PSp N hB).toBase m q.1).2 c) q := by
    have e1 : (fun q : (𝓕.PSp N hB) m × (K.pts → E2) => ((𝓕.PSp N hB).toBase m q.1).2 c) = fun q => D q.1 c := funext fun q => by rw [(h q.1).2.2]
    rw [e1]
    exact (contDiff_pi.1 (D.contDiff.comp contDiff_fst) c).contDiffAt
  have h3 : ContDiffAt ℝ ∞ (fun q : (𝓕.PSp N hB) m × (K.pts → E2) => 𝓕.moveXi K q.2 c) q := contDiffAt_pi.2 fun i => by
    unfold moveXi
    split_ifs with hi
    · exact (contDiff_pi.1 contDiff_snd _).contDiffAt
    · exact contDiffAt_const
  exact (h1.prodMk h2).prodMk h3

/-- **`w_p` on the core**: it is `s_i ∗ ũ_i` on the floor `i`. -/
theorem conVal_core (hβ : IsCutoff β) (q : (𝓕.PSp N hB) 0 × (K.pts → E2)) {c : I} {y : (Y c).S} (hy : y ∉ (𝓕.S.G c).𝒟.union) (hp : (⟨c, y⟩ : (NodedSurface.sigma Y).S) ∉ B.punct) :
    𝓕.conVal K β q c ((𝓕.S.G c).𝒟.proj _ y) = tShift (gluedShift q.1.1.1 (flo hB ⟨c, y⟩)) (mapOf δ 𝓕.𝔅 L hB q.1.1.2.2 ⟨c, y⟩) := by
  refine (vecGlue_core hβ fun x _ hx => hy (mem_union.2 ⟨x, disk_subset_cdisk _ _ hx⟩)).trans ?_
  exact shiftedMap_apply 𝓕.𝔅 L q.1.1 hp

/-- The lifts `Φ_υ` of `φ_x⁻¹` at the anchors `υ`. -/
def IsAnchorLift (g : ∀ c, MovingGerm (𝓕.T.F c)) (Φ : ∀ υ : (NodedSurface.sigma Y).S, MoveSpace (𝓕.T.F υ.1) × (Y υ.1).S → (Y υ.1).S) : Prop :=
  ∀ [∀ c, Fintype (markedPieces B P c).marks], ∀ i, ∀ υ ∈ A.Υ i,
    (∀ᶠ y in 𝓝 (moveZero (𝓕.T.F υ.1), υ.2), ContMDiffAt (𝓘(ℝ, MoveSpace (𝓕.T.F υ.1)).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ (Φ υ) y) ∧ Φ υ (moveZero (𝓕.T.F υ.1), υ.2) = υ.2 ∧
    ∀ᶠ z in 𝓝 (moveZero (𝓕.T.F υ.1), υ.2), Φ υ z ∈ (𝓕.S.G υ.1).𝒟.dom (GluingProfile.exponential.par (moveTau (𝓕.T.F υ.1) z.1).1) ∧
      (𝓕.S.G υ.1).𝒟.proj (GluingProfile.exponential.par (moveTau (𝓕.T.F υ.1) z.1).1) (Φ υ z) =
        (g υ.1).inv (moveTau (𝓕.T.F υ.1) z.1) ((𝓕.S.G υ.1).𝒟.proj ((𝓕.T.F υ.1).c .exponential ((g υ.1).μ (moveTau (𝓕.T.F υ.1) z.1))) z.2)

variable (A) in
theorem exists_anchorLift [∀ c, Fintype (markedPieces B P c).marks] (g : ∀ c, MovingGerm (𝓕.T.F c)) (hA : ∀ i, ∀ υ ∈ A.Υ i, υ.2 ∉ (𝓕.S.G υ.1).𝒟.union) :
    ∃ Φ, 𝓕.IsAnchorLift (A := A) g Φ := by
  have h : ∀ υ : (NodedSurface.sigma Y).S, ∃ Φ : MoveSpace (𝓕.T.F υ.1) × (Y υ.1).S → (Y υ.1).S, ∀ i, υ ∈ A.Υ i →
      (∀ᶠ y in 𝓝 (moveZero (𝓕.T.F υ.1), υ.2), ContMDiffAt (𝓘(ℝ, MoveSpace (𝓕.T.F υ.1)).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ Φ y) ∧ Φ (moveZero (𝓕.T.F υ.1), υ.2) = υ.2 ∧
      ∀ᶠ z in 𝓝 (moveZero (𝓕.T.F υ.1), υ.2), Φ z ∈ (𝓕.S.G υ.1).𝒟.dom (GluingProfile.exponential.par (moveTau (𝓕.T.F υ.1) z.1).1) ∧
        (𝓕.S.G υ.1).𝒟.proj (GluingProfile.exponential.par (moveTau (𝓕.T.F υ.1) z.1).1) (Φ z) =
          (g υ.1).inv (moveTau (𝓕.T.F υ.1) z.1) ((𝓕.S.G υ.1).𝒟.proj ((𝓕.T.F υ.1).c .exponential ((g υ.1).μ (moveTau (𝓕.T.F υ.1) z.1))) z.2) := fun υ => by
    by_cases hυ : ∃ i, υ ∈ A.Υ i
    · obtain ⟨i, hi⟩ := hυ
      obtain ⟨Φ, h1⟩ := (g υ.1).exists_lift_inv (hA i υ hi)
      exact ⟨Φ, fun _ _ => h1⟩
    · exact ⟨fun z => z.2, fun i hi => absurd ⟨i, hi⟩ hυ⟩
  choose Φ hΦ using h
  refine ⟨Φ, fun {_} i υ hi => ?_⟩
  convert hΦ υ i hi

variable (Φ : ∀ υ : (NodedSurface.sigma Y).S, MoveSpace (𝓕.T.F υ.1) × (Y υ.1).S → (Y υ.1).S)

/-- **The formula for `E` near the centre**: `E(p, x)` is given by `ũ(x_z)` and `ũ(Φ_υ(ã(p), v, x))`. -/
def conLoc (q : (𝓕.PSp N hB) 0 × (K.pts → E2)) (z : K.pts) : (K.type z.1).tgt :=
  (K.type z.1).eqn (mapOf δ 𝓕.𝔅 L hB q.1.1.2.2 ⟨z.1.1, 𝓕.conPt K q.2 z⟩)
    (((A.Υ (flo hB z.1)).card : ℝ)⁻¹ * ∑ υ ∈ A.Υ (flo hB z.1), (mapOf δ 𝓕.𝔅 L hB q.1.1.2.2 ⟨υ.1, Φ υ (𝓕.moveW K q υ.1, υ.2)⟩).1)

theorem continuousAt_moveW [∀ c, Fintype (markedPieces B P c).marks] (v₀ : (ZSp δ hB N) 0) (c : I) :
    ContinuousAt (fun q : (𝓕.PSp N hB) 0 × (K.pts → E2) => 𝓕.moveW K q c) (𝓕.pZero N hB v₀, 𝓕.xiZero K) :=
  (𝓕.contDiffAt_moveW K 0 (q := (𝓕.pZero N hB v₀, 𝓕.xiZero K)) (mem_glueDom_zero (a := 0) (fun e => (norm_zero (E := ℂ)).trans_lt (by norm_num)) v₀).1 c).continuousAt

theorem continuousAt_conPt (v₀ : (ZSp δ hB N) 0) (z : K.pts) :
    ContinuousAt (fun q : (𝓕.PSp N hB) 0 × (K.pts → E2) => 𝓕.conPt K q.2 z) (𝓕.pZero N hB v₀, 𝓕.xiZero K) := by
  have h1 : ContinuousAt (chartAt (H := E2) (M := (Y z.1.1).S) z.1.2).symm (𝓕.xiZero K z) := (chartAt (H := E2) (M := (Y z.1.1).S) z.1.2).continuousAt_symm (mem_chart_target E2 _)
  exact ContinuousAt.comp (f := fun q : (𝓕.PSp N hB) 0 × (K.pts → E2) => q.2 z) h1 ((continuous_apply z).comp continuous_snd).continuousAt

theorem eventually_conFun_eq [∀ c, Fintype (markedPieces B P c).marks] (hβ : IsCutoff β) (hA : ∀ i, ∀ υ ∈ A.Υ i, υ.2 ∉ (𝓕.S.G υ.1).𝒟.union) (hΦ : 𝓕.IsAnchorLift (A := A) g Φ)
    (v₀ : (ZSp δ hB N) 0) : ∀ᶠ q in 𝓝 (𝓕.pZero N hB v₀, 𝓕.xiZero K), ∀ z, 𝓕.conFun K β g q z = 𝓕.conLoc K Φ q z := by
  -- points near a point of the core
  have near : ∀ {c : I} {y₀ : (Y c).S} (_ : y₀ ∉ (𝓕.S.G c).𝒟.union) (_ : (⟨c, y₀⟩ : (NodedSurface.sigma Y).S) ∉ B.punct) {f : (𝓕.PSp N hB) 0 × (K.pts → E2) → (Y c).S}
      (_ : ContinuousAt f (𝓕.pZero N hB v₀, 𝓕.xiZero K)) (_ : f (𝓕.pZero N hB v₀, 𝓕.xiZero K) = y₀),
      ∀ᶠ q in 𝓝 (𝓕.pZero N hB v₀, 𝓕.xiZero K), 𝓕.conVal K β q c ((𝓕.S.G c).𝒟.proj _ (f q)) =
        tShift (gluedShift q.1.1.1 (flo hB ⟨c, y₀⟩)) (mapOf δ 𝓕.𝔅 L hB q.1.1.2.2 ⟨c, f q⟩) := by
    intro c y₀ h1 h2 f hf h0
    have h3 : ∀ᶠ y in 𝓝 y₀, y ∉ (𝓕.S.G c).𝒟.union := isClosed_union.isOpen_compl.mem_nhds h1
    have h4 : ∀ᶠ y : (Y c).S in 𝓝 y₀, (⟨c, y⟩ : (NodedSurface.sigma Y).S) ∉ B.punct ∧ B.floor ⟨c, y⟩ = B.floor ⟨c, y₀⟩ :=
      (continuous_sigmaMk (σ := fun c => (Y c).S)).continuousAt.eventually (hB.eventually_nhds h2)
    have hf' : Tendsto f (𝓝 (𝓕.pZero N hB v₀, 𝓕.xiZero K)) (𝓝 y₀) := h0 ▸ hf
    filter_upwards [hf'.eventually h3, hf'.eventually h4] with q a1 a2
    rw [𝓕.conVal_core K hβ q a1 a2.1, show flo hB ⟨c, f q⟩ = flo hB ⟨c, y₀⟩ from Fin.ext a2.2]
  refine eventually_all.2 fun z => ?_
  have k1 := near (𝓕.con_notMem_union K hB z) (K.notMem_punct z.2 (K.self_mem z.2)) (𝓕.continuousAt_conPt K v₀ z) (𝓕.conPt_zero K z)
  have k2 : ∀ᶠ q in 𝓝 (𝓕.pZero N hB v₀, 𝓕.xiZero K), ∀ υ ∈ A.Υ (flo hB z.1),
      𝓕.conVal K β q υ.1 ((g υ.1).inv (𝓕.conTau K q υ.1) ((𝓕.S.G υ.1).𝒟.proj ((𝓕.T.F υ.1).c .exponential ((g υ.1).μ (𝓕.conTau K q υ.1))) υ.2)) =
        tShift (gluedShift q.1.1.1 (flo hB z.1)) (mapOf δ 𝓕.𝔅 L hB q.1.1.2.2 ⟨υ.1, Φ υ (𝓕.moveW K q υ.1, υ.2)⟩) :=
    (Finset.eventually_all _).2 fun υ hυ => by
      obtain ⟨a1, a2, a3⟩ := hΦ _ υ hυ
      have h1 : ContinuousAt (fun q : (𝓕.PSp N hB) 0 × (K.pts → E2) => (𝓕.moveW K q υ.1, υ.2)) (𝓕.pZero N hB v₀, 𝓕.xiZero K) := (𝓕.continuousAt_moveW K v₀ υ.1).prodMk continuousAt_const
      have h0 : (𝓕.moveW K (𝓕.pZero N hB v₀, 𝓕.xiZero K) υ.1, υ.2) = (moveZero (𝓕.T.F υ.1), υ.2) := by rw [𝓕.moveW_zero K v₀]
      have h2 : ContinuousAt (Φ υ) (𝓕.moveW K (𝓕.pZero N hB v₀, 𝓕.xiZero K) υ.1, υ.2) := by rw [h0]; exact a1.self_of_nhds.continuousAt
      have h3 := near (hA _ υ hυ) (A.off _ υ hυ) (ContinuousAt.comp (f := fun q : (𝓕.PSp N hB) 0 × (K.pts → E2) => (𝓕.moveW K q υ.1, υ.2)) h2 h1) ((congrArg (Φ υ) h0).trans a2)
      have h1' : Tendsto (fun q : (𝓕.PSp N hB) 0 × (K.pts → E2) => (𝓕.moveW K q υ.1, υ.2)) (𝓝 (𝓕.pZero N hB v₀, 𝓕.xiZero K)) (𝓝 (moveZero (𝓕.T.F υ.1), υ.2)) := h0 ▸ h1
      have h4 := h1'.eventually a3
      filter_upwards [h3, h4] with q b1 b2
      rw [show flo hB z.1 = flo hB ⟨υ.1, υ.2⟩ from Fin.ext (A.floor _ υ hυ).symm]
      exact (congrArg (𝓕.conVal K β q υ.1) b2.2.symm).trans b1
  filter_upwards [k1, k2] with q b1 b2
  have hc : ((A.Υ (flo hB z.1)).card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 (A.nonempty _))
  have b3 : 𝓕.conMean K β g q (flo hB z.1) =
      ((A.Υ (flo hB z.1)).card : ℝ)⁻¹ * ∑ υ ∈ A.Υ (flo hB z.1), (mapOf δ 𝓕.𝔅 L hB q.1.1.2.2 ⟨υ.1, Φ υ (𝓕.moveW K q υ.1, υ.2)⟩).1 + gluedShift q.1.1.1 (flo hB z.1) := by
    rw [conMean, Finset.sum_congr rfl fun υ hυ => congrArg Prod.fst (b2 υ hυ)]
    simp only [tShift]
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_add, inv_mul_cancel_left₀ hc]
  rw [conFun, b1, b3]
  exact (K.type z.1).eqn_shift _ _ _

end BuildingFamily

end Function

end SFT
