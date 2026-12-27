import SFT.Orientation.VariationsFaceTheta
import SFT.Orientation.ChartFloors
import SFT.Orientation.CentreNear

/-!
# The variation of a glued surface in the variations of the floors and the constants at the necks

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 9.2 and §18.3; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

Let `y` be glued from a building without nodes inside the floors, with all gluing parameters `r_l > 0`. The variations of its surface have the coordinates `dR_z + i dϑ_z` at the necks and `dv` on the pieces.

* **`ChartData.exists_neckVarsEquiv`**: these coordinates as an isomorphism `γ`, complex linear, and the variation in the direction `t` in terms of the constants of `t`.
* `ChartData.domainVar_rot`, `ChartData.glVar_rot`: the complex structures are the multiplication by `i`. `DomainVar.rot_partE`: the one of the surface is the one of its parts.
* **`ChartData.exists_gammaFloors`**: the variations of the surface are the variations of the upper floors, those of the lowest floor, and the constants at the necks.

**Convention at an interface.** The constants at a puncture are pairs `(b, λ)`, with the limit `(b, λ q'(t))` for the parametrization `q` in the coordinate of this puncture. The slope `A`, `q' = A R`, has opposite signs at the two ends of a neck. So the constants of the two ends are compared as `ζ = b + i A λ`, the components along `∂_a` and the Reeb field, as in `cstRead`
(`InterfaceConstants.lean`). With `T` the period and `ϑ' = -(λ' + λ)` the derivative of the angle, `ζ_upper - ζ_lower = (c' - c) + i T ϑ'`. So the variation at the neck is `(ζ_upper - ζ_lower) / T`, up to the derivative of the length in the gluing parameter `r`, and no sign occurs.

The hypothesis `IsEmpty (FloorNode _)` is about the nodes inside the floors only. The number of the interfaces and the number of the necks at an interface are arbitrary, with any orbits; the set of necks may be empty.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.GroupoidalCategory
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface BuildingFamily Perturbation EndSystem EndBundle ChartData Filler SecCoord SFT.Orientation Building Polyfold.SBLocalization

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-- A pair of points of a disjoint union, both in one part, determines the part and the pair. -/
theorem sym2_mk_inj {I : Type*} {S : I → Type*} {c c' : I} {e : Sym2 (S c)} {e' : Sym2 (S c')} (h : Sym2.map (Sigma.mk c) e = Sym2.map (Sigma.mk c') e') : ∃ hc : c = c', hc ▸ e = e' := by
  have hc : c = c' := by
    induction e using Sym2.inductionOn with
    | hf x y =>
      have h1 : (⟨c, x⟩ : (c : I) × S c) ∈ Sym2.map (Sigma.mk c') e' := h ▸ Sym2.mem_map.2 ⟨x, Sym2.mem_mk_left _ _, rfl⟩
      obtain ⟨a, -, ha⟩ := Sym2.mem_map.1 h1
      exact (congrArg Sigma.fst ha).symm
  subst hc
  exact ⟨rfl, Sym2.map.injective sigma_mk_injective h⟩

/-! ## 1. The coordinates at the necks -/

section Gamma

variable (X : ChartData δ)

/-- Without nodes inside the floors every nodal pair of a piece is a pair at an interface. -/
theorem ChartData.pair_of_node [IsEmpty (FloorNode X.B)] (c : X.I) (e : (markedPieces X.B X.P c).X.nodes) : ∃ z : IfacePair X.B, Sym2.map (Sigma.mk c) e.1 = s(z.1.1, z.1.2) := by
  rcases nodes_cases X.hB (⟨Sym2.map (Sigma.mk c) e.1, ⟨c, e.1, e.2, rfl⟩⟩ : (NodedSurface.sigma X.Y).nodes) with ⟨z, h⟩ | ⟨e', -⟩
  · exact ⟨z, congrArg Subtype.val h⟩
  · exact isEmptyElim e'

/-- Every pair at an interface is a nodal pair of one of the pieces. -/
theorem ChartData.node_of_iface (z : IfacePair X.B) : ∃ (c : X.I) (e : (markedPieces X.B X.P c).X.nodes), Sym2.map (Sigma.mk c) e.1 = s(z.1.1, z.1.2) := by
  obtain ⟨c, q, hq, h⟩ := z.2.1
  exact ⟨c, ⟨q, hq⟩, h.symm⟩

variable {X}

/-- For `r_l > 0` the gluing parameters at the interfaces are not zero. -/
theorem ChartData.parO_ne_zero {p₀ : X.Sp 0} (hp : p₀ ∈ X.O) (hr : ∀ l, 0 < p₀.1.1 l) (c : X.I) (e : (markedPieces X.B X.P c).X.nodes) {z : IfacePair X.B} (he : Sym2.map (Sigma.mk c) e.1 = s(z.1.1, z.1.2)) : (X.𝓕.parO p₀ c).1.1 e ≠ 0 := by
  have e0 : (X.𝓕.parO p₀ c).1 = X.𝓕.famPar p₀ c := optO_val _ ((goodAt hp).param c)
  have k0 : (X.𝓕.parO p₀ c).1.1 e = _root_.SFT.glPar p₀.1 s(z.1.1, z.1.2) := by rw [e0]; exact congrArg (_root_.SFT.glPar p₀.1) he
  rw [k0]
  exact fun h => (hr _).ne' ((glPar_iface_eq_zero_iff (mem_glueDom hp) z).1 h)

/-- **Coordinates on the variations of the glued surface.** For a point `p₀` of the chart with all `r_l > 0`, and without nodes inside the floors, the variations of the surface of `p₀` are the pairs of a variation `v` of the pieces and a number `x_z = dR_z + i dϑ_z` for every neck `z`. The isomorphism `γ` is complex linear, and the variation in the direction `w` is
`γ (v̇, x)` with `x_z = (φ'(r) ṙ + ċ' - ċ, T ϑ̇) / T`, `T` the period at `z`. The second factor is written with `neckScale`, for the periods in both components. There may be several interfaces and several necks. -/
theorem ChartData.exists_neckVarsEquiv {p₀ : X.Sp 0} (hp : p₀ ∈ X.O) (hr : ∀ l, 0 < p₀.1.1 l) [IsEmpty (FloorNode X.B)] :
    ∃ γ : (X.𝓕.DefPar × (IfacePair X.B → ℝ × ℝ)) ≃L[ℝ] NeckVars X.𝓕 p₀,
      (∀ (v : X.𝓕.DefPar) x c, γ (fun c => Complex.I • v c, rotK _ x) c = Complex.I • γ (v, x) c) ∧
      ∀ w, X.glPar p₀ w = γ (w.2, neckScale (fun z => perOf X.B z.1.1) (fun z => perOf X.B z.1.1) (fun z => perOf_pos z.1.1) (fun z => perOf_pos z.1.1) fun z =>
        (deriv Neck.expProfile (p₀.1.1 (ifaceIdx X.hB z)) * w.1.1 (ifaceIdx X.hB z) + ((ifPar X.hB z w.1.2.2).2.1 - (ifPar X.hB z w.1.2.2).1), perOf X.B z.1.1 * (ifPar X.hB z w.1.2.2).2.2.2)) := by
  choose Z hZ using X.pair_of_node
  choose cz ez hez using X.node_of_iface
  have hne := fun c e => X.parO_ne_zero hp hr c e (hZ c e)
  have hZe : ∀ z, Z (cz z) (ez z) = z := fun z => IfacePair.ext_sym ((hZ _ _).symm.trans (hez z))
  let g : (X.𝓕.DefPar × (IfacePair X.B → ℝ × ℝ)) →ₗ[ℝ] NeckVars X.𝓕 p₀ :=
    { toFun := fun y c => ((⟨fun e => (⟨(y.2 (Z c e)).1, (y.2 (Z c e)).2⟩ : ℂ), fun e h => absurd h (hne c e)⟩ : (X.𝓕.T.F c).Npar (X.𝓕.parO p₀ c)), y.1 c)
      map_add' := fun y y' => rfl
      map_smul' := fun r y => funext fun c => Prod.ext (Subtype.ext (funext fun e => by
          change (⟨r * _, r * _⟩ : ℂ) = r • (⟨_, _⟩ : ℂ)
          exact Complex.ext (Complex.smul_re r (⟨_, _⟩ : ℂ)).symm (Complex.smul_im r (⟨_, _⟩ : ℂ)).symm)) rfl }
  have g1 : ∀ y c e, (g y c).1.1 e = ⟨(y.2 (Z c e)).1, (y.2 (Z c e)).2⟩ := fun _ _ _ => rfl
  have g2 : ∀ y c, (g y c).2 = y.1 c := fun _ _ => rfl
  have hb : Bijective g := by
    constructor
    · intro y y' h
      refine Prod.ext (funext fun c => (g2 y c).symm.trans ((congrArg (fun w : NeckVars X.𝓕 p₀ => (w c).2) h).trans (g2 y' c))) (funext fun z => ?_)
      have h1 : (g y (cz z)).1.1 (ez z) = (g y' (cz z)).1.1 (ez z) := by rw [h]
      rw [g1, g1, hZe] at h1
      exact Prod.ext (congrArg Complex.re h1) (congrArg Complex.im h1)
    · intro w
      refine ⟨(fun c => (w c).2, fun z => (((w (cz z)).1.1 (ez z)).re, ((w (cz z)).1.1 (ez z)).im)), funext fun c => Prod.ext (Subtype.ext (funext fun e => ?_)) rfl⟩
      have key : ∀ (c' : X.I) (e' : (markedPieces X.B X.P c').X.nodes), (Sym2.map (Sigma.mk c') e'.1 : Sym2 (NodedSurface.sigma X.Y).S) = Sym2.map (Sigma.mk c) e.1 → (w c').1.1 e' = (w c).1.1 e := by
        intro c' e' h
        obtain ⟨h1, h2⟩ := sym2_mk_inj h
        subst h1
        exact congrArg (w c').1.1 (Subtype.ext h2)
      exact Eq.trans (Complex.ext rfl rfl) (key _ _ ((hez _).trans (hZ c e).symm))
  refine ⟨(LinearEquiv.ofBijective g hb).toContinuousLinearEquiv, fun v x c => ?_, fun w => ?_⟩
  · change g _ c = Complex.I • g _ c
    refine Prod.ext (Subtype.ext (funext fun e => ?_)) rfl
    change (⟨-(x (Z c e)).2, (x (Z c e)).1⟩ : ℂ) = Complex.I * ⟨(x (Z c e)).1, (x (Z c e)).2⟩
    exact Complex.ext (by simp) (by simp)
  · change _ = g _
    funext c
    obtain ⟨h1, h2⟩ := glPar_formula hp hr c w
    refine Prod.ext (Subtype.ext (funext fun e => ?_)) h1
    refine (h2 (Z c e) e (hZ c e)).trans ?_
    have hT := (perOf_pos (B := X.B) (Z c e).1.1).ne'
    refine Eq.trans ?_ (g1 _ c e).symm
    refine Complex.ext ?_ ?_
    · rw [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]; rfl
    · rw [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add]
      exact (inv_mul_cancel_left₀ hT _).symm

end Gamma

/-! ## 2. The complex structure on the parts -/

section Parts

/-- The complex structure does not depend on the name of the structure on the surface. -/
theorem DomainVar.rot_castJ {M : Type} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M] {k k' : AlmostComplexStructure E2 M} {Z : Set M} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (e : k = k') (𝒱 : DomainVar k Z V) (v : V) :
    (𝒱.castJ e).rot v = 𝒱.rot v := by subst e; rfl

/-- **The complex structure of the variations of the domain** at the centre of a chart is the multiplication by `i`. -/
theorem ChartData.domainVar_rot (X : ChartData δ) (v : X.𝓕.DefPar) (c : X.I) : X.𝓕.domainVar.rot v c = Complex.I • v c := by
  refine (rot_sigma X.𝓕.pieceVar v c).trans ?_
  refine (DomainVar.rot_castJ (M := (markedPieces X.B X.P c).X.S) (X.𝓕.S.G c).𝔡.j_zero (DomainVar.ofGood (X.𝓕.S.G c).𝔡) (v c)).trans ?_
  exact DomainVar.ofGoodAt_rot (X.𝓕.S.G c).𝔡 (X.𝓕.S.G c).𝔡.zero_mem (X.𝓕.complex c) (v c)

variable {X : NodedSurface} {W : EndSystem X} [Fintype W.Γ] {I : Type} [Fintype I] {𝒰 : W.Partition I} [∀ i, Fintype (𝒰.sys i).Γ] {Z : Set X.S} [DecidableEq I] [Nonempty I] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (p : ∀ i, (𝒰.surf i).S) {𝒱 : DomainVar X.j Z V}

/-- **The complex structure of the variations is the one of the parts.** -/
theorem DomainVar.rot_partE (hs : 𝒱.IsDivided 𝒰) (v : ∀ i, 𝒱.partV 𝒰 i) :
    DomainVar.partE hs (fun i => (DomainVar.restr 𝒰 p 𝒱 (DomainVar.partE hs) (DomainVar.partE_val _) i).rot (v i)) = 𝒱.rot (DomainVar.partE hs v) := by
  have h0 : ∀ i, Nonempty (𝒰.surf i).S := fun i => ⟨p i⟩
  have h0' : Nonempty X.S := ⟨𝒰.val (Classical.arbitrary I) (p _)⟩
  refine (congrArg (DomainVar.partE hs) (funext fun i => ?_)).trans ((DomainVar.partE hs).apply_symm_apply _)
  let π := (𝒰.emb p i).pullH (X := X.conn) (X' := (𝒰.surf i).conn) (Z := Z) (Z' := 𝒰.val i ⁻¹' Z) fun _ h => h
  have h1 : ∀ w : ∀ i, 𝒱.partV 𝒰 i, (DomainVar.restr 𝒰 p 𝒱 (DomainVar.partE hs) (DomainVar.partE_val _) i).cls (w i) = π (𝒱.cls (DomainVar.partE hs w)) := fun w =>
    congrArg (General.H1.mk (𝒰.surf i).j (𝒰.val i ⁻¹' Z)) (Omega01.ext fun y e => congrArg (fun T : E2 →L[ℝ] E2 => T e) ((DomainVar.restr_val 𝒰 p 𝒱 (DomainVar.partE hs) (DomainVar.partE_val _) w i y).trans (𝒰.pull_val p _ i y).symm))
  refine (DomainVar.restr 𝒰 p 𝒱 (DomainVar.partE hs) (DomainVar.partE_val _) i).cls.injective ?_
  rw [h1, (DomainVar.partE hs).apply_symm_apply, DomainVar.cls_rot, DomainVar.cls_rot, h1]
  exact (map_smul π Complex.I (𝒱.cls (DomainVar.partE hs v))).symm

end Parts

/-! ## 3. The variation of the glued surface in the variations of the floors and the constants -/

section Floors

attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds Perturbation.marksFintype

variable {X X' : ChartData δ}

/-- **The complex structure of the variations of the glued surface** is the multiplication by `i` on `dR + i dϑ` and on the variations of the pieces. -/
theorem ChartData.glVar_rot {p₀' : X'.Sp 0} {hp' : p₀' ∈ X'.O} {Φ₀ : Building.Iso (X.glued X.center X.center_mem) (X'.glued p₀' hp')} (C : Perturbation.Change X X' hp' Φ₀)
    [Nonempty X.Srf.S] [Nonempty (NodedSurface.sigma (X'.glPieces p₀')).S] (w : NeckVars X'.𝓕 p₀') : C.glVar.rot w = fun c => Complex.I • w c := funext fun c =>
  DomainVar.rot_pullSigma C.glIso (fun c' => neckVarN (X'.𝓕.parO p₀' c') (X'.𝓕.T.isUniformizing c')) (fun _ w => Complex.I • w) (fun c w => neckVarN_rot (X'.𝓕.parO p₀' c) (X'.𝓕.T.isUniformizing c) (X'.𝓕.complex c) w) w c

/-- **The variations of the glued surface are the variations of the upper floors, those of the lowest floor, and the constants at the necks.** Let `𝒱` be variations at the centre of `X'` in the classes of the variations of the chart, divided into those of the upper floors and those of the lowest floor. The isomorphism `γ` takes the complex structures of the two parts and
`(a, b) ↦ (-b, a)` at the necks to the complex structure of the variations of the glued surface. The variation of the glued surface in the direction `t` is `γ ((v₂, v₁), x)`, with `v₂`, `v₁` the parts of `v̇` and `x_z = (φ'(r) ṙ + ċ' - ċ, T ϑ̇) / T`; in the coordinates `ζ = b + i A λ` of the constants this is `(ζ_upper - ζ_lower + φ'(r) ṙ) / T`.
Only the nodes inside the floors are excluded; any number of necks with any orbits is allowed. -/
theorem ChartData.exists_gammaFloors {p₀' : X'.Sp 0} {hp' : p₀' ∈ X'.O} {Φ₀ : Building.Iso (X.glued X.center X.center_mem) (X'.glued p₀' hp')} (C : Perturbation.Change X X' hp' Φ₀)
    [Nonempty X.Srf.S] [Nonempty (NodedSurface.sigma (X'.glPieces p₀')).S] (hr : ∀ l, 0 < p₀'.1.1 l) [IsEmpty (FloorNode X'.B)] [∀ i, Fintype (X'.floorPart.sys i).Γ] (p : ∀ i, (X'.floorPart.surf i).S)
    {𝒱 : DomainVar X'.Srf.j {x : X'.Srf.S | x.2 ∈ (markedPieces X'.B X'.P x.1).Z} X'.𝓕.DefPar} (hs : 𝒱.IsDivided X'.floorPart) (hcl : ∀ v, General.H1.mk X'.Srf.j {x : X'.Srf.S | x.2 ∈ (markedPieces X'.B X'.P x.1).Z} (𝒱.A v) = General.H1.mk X'.Srf.j {x : X'.Srf.S | x.2 ∈ (markedPieces X'.B X'.P x.1).Z} (X'.𝓕.domainVar.A v)) :
    ∃ γ : ((𝒱.partV X'.floorPart true × 𝒱.partV X'.floorPart false) × (IfacePair X'.B → ℝ × ℝ)) ≃L[ℝ] NeckVars X'.𝓕 p₀',
      (∀ v w x, γ (((ChartData.partVar p hs true).rot v, (ChartData.partVar p hs false).rot w), rotK _ x) = C.glVar.rot (γ ((v, w), x))) ∧
      ∀ t (v : ∀ i, 𝒱.partV X'.floorPart i), DomainVar.partE hs v = t.2 → X'.glPar p₀' t = γ ((v true, v false), neckScale (fun z => perOf X'.B z.1.1) (fun z => perOf X'.B z.1.1) (fun z => perOf_pos z.1.1) (fun z => perOf_pos z.1.1) fun z =>
        (deriv Neck.expProfile (p₀'.1.1 (ifaceIdx X'.hB z)) * t.1.1 (ifaceIdx X'.hB z) + ((ifPar X'.hB z t.1.2.2).2.1 - (ifPar X'.hB z t.1.2.2).1), perOf X'.B z.1.1 * (ifPar X'.hB z t.1.2.2).2.2.2)) := by
  obtain ⟨γ, h1, h2⟩ := X'.exists_neckVarsEquiv hp' hr
  let b := boolE fun i => 𝒱.partV X'.floorPart i
  have hb : ∀ v : ∀ i, 𝒱.partV X'.floorPart i, b (v true, v false) = v := fun v => funext fun i => by cases i <;> rfl
  let g := b.trans (DomainVar.partE hs)
  have a1 : ∀ v w, g ((ChartData.partVar p hs true).rot v, (ChartData.partVar p hs false).rot w) = fun c => Complex.I • g (v, w) c := fun v w => by
    have a2 : b ((ChartData.partVar p hs true).rot v, (ChartData.partVar p hs false).rot w) = fun i => (ChartData.partVar p hs i).rot (b (v, w) i) := funext fun i => by cases i <;> rfl
    exact (congrArg (DomainVar.partE hs) a2).trans ((DomainVar.rot_partE p hs (b (v, w))).trans ((DomainVar.rot_congr hcl _).trans (funext fun c => X'.domainVar_rot _ c)))
  refine ⟨(g.prodCongr (ContinuousLinearEquiv.refl ℝ (IfacePair X'.B → ℝ × ℝ))).trans γ, fun v w x => ?_, fun t v hv => ?_⟩
  · exact (congrArg (fun q => γ (q, rotK _ x)) (a1 v w)).trans ((funext fun c => h1 (g (v, w)) x c).trans (ChartData.glVar_rot C (γ (g (v, w), x))).symm)
  · exact (h2 t).trans (congrArg (fun q => γ (q, _)) ((congrArg (DomainVar.partE hs) (hb v)).trans hv).symm)

end Floors

end SFT
