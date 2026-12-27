import SFT.Building.PubBuildingIff
import SFT.Building.LevelFunctions
import SFT.Building.MapSpaceCenter

/-!
# Convergence of holomorphic buildings by diffeomorphisms

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 4.5 (convergence of the domains, CRS1–CRS3), 7.3 (convergence of the maps, CHC1 and CHC2) and Theorem 10.1.
The domains are compared by maps `φ_n` from the domain `X` of the limit, cut at the set `D` of its nodal points, to the domain `Z_n` of `B_n`.

* `RayLim`: the limit of a map along the rays of a coordinate disc, uniformly in the direction.  The surface which is obtained from `X` by replacing each nodal point by a circle is described by these limits.
* `PubMap`: the conditions on one `φ_n`: P1 (`φ_n` is an embedding of `X ∖ D`, special points correspond) and P2 (CRS1).
* **`PubLim B B_n`**: P1–P5, where P3 is CRS2, P4 is CHC1, and P5 is CHC2.
* `PubLim.refl`: the constant sequence converges.

*Differences to the text of 4.5 and 7.3.*
* The extra marked points which make the domains stable, the geodesic property of the special curves, the smoothness of `φ_n` across the special circles, and CRS3 are not asked for.  So P1–P4 follow from the conditions in the text.
* The extra marked points appear only through the finite set `E`: near the points of `E` no convergence of the complex structures is asked for, because CRS2 is a statement off the marked points.
* P5: the shifts respect the levels of `B_n`: there is a monotone map `g` from the floors of `B` onto those of `B_n`, and the floor `j` lies in the floor `g j`.  This is the way in which the limit is constructed in 10.2, where the levels are
  treated separately, and we read 7.3 in this sense.  One `g` for all `n` is obtained after passing to a subsequence.  The map `g` is not in the text of 7.3.
* The definition is meant for a connected limit `B`, together with `IsPubBuilding B`.  If `g (j + 1) = g j`, then `s (j + 1) n - s j n → ∞` for connected `B`; this is not a clause.  For a disconnected `B` it does not follow: let `B_n` consist of
  two constant spheres on one floor, with constant shifts, and let `B` have the same spheres on two floors; then all clauses hold with `φ_n = id`.
* The angle at a node inside a floor is a part of the data `r`; the buildings carry angles only at the interfaces.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology
open scoped ContDiff Manifold
open GWMemoir GWMemoir.General

noncomputable section

namespace SFT

open NodedSurface

/-! ## 1. Limits along rays -/

/-- **`f(ρ θ) → q(θ)` for `ρ → 0`, `ρ > 0`**, locally uniformly in `θ`, so uniformly on the circle. -/
def RayLim {T : Type} [TopologicalSpace T] (f : ℂ → T) (q : Circle → T) : Prop :=
  ∀ θ : Circle, Tendsto (fun p : ℝ × Circle => f ((p.1 : ℂ) * (p.2 : ℂ))) (𝓝[>] 0 ×ˢ 𝓝 θ) (𝓝 (q θ))

/-- The direction of a complex number. -/
def dirOf (z : ℂ) : ℂ := z / (‖z‖ : ℂ)

theorem dirOf_mul {ρ : ℝ} (hρ : 0 < ρ) (θ : Circle) : dirOf ((ρ : ℂ) * θ) = θ := by
  have h : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  rw [dirOf, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hρ.le]
  field_simp

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {N : ℕ} {H : StableHamiltonian E Q N}

/-- **The number of an angle**: `(v, w)` belongs to the angle if and only if `dχ(v) dχ'(w)` is a positive multiple of `r`. -/
def AngleNum (X : NodedSurface) (A : Set (E2 × E2)) (χ χ' : OpenPartialHomeomorph X.S ℂ) (x y : X.S) (r : Circle) : Prop :=
  ∀ v w : E2, (v, w) ∈ A ↔ ∃ ρ : ℝ, 0 < ρ ∧ X.dφ χ x v * X.dφ χ' y w = (ρ : ℂ) * r

/-! ## 2. One map -/

section One

variable {X Z : NodedSurface}

/-- **A closed curve in place of the pair `{x, y}`**: both sides of the cut converge to the curve `Γ`, with the matching `θ ↔ r θ⁻¹`. -/
structure CurveAt (χ χ' : OpenPartialHomeomorph X.S ℂ) (r : Circle) (φ : X.S → Z.S) (Γ : Circle → Z.S) : Prop where
  continuous : Continuous Γ
  injective : Injective Γ
  notMem : ∀ θ, Γ θ ∉ Z.nodalPts
  lim : RayLim (fun z => φ (χ.symm z)) Γ
  lim' : RayLim (fun z => φ (χ'.symm z)) fun θ => Γ (r * θ⁻¹)

/-- **The side of a nodal point `p`**: `φ_n` extends to the circles of directions at `x` and `p` by a homeomorphism `h`. -/
structure SideAt (χ : OpenPartialHomeomorph X.S ℂ) (φ : X.S → Z.S) (p : Z.S) (ψ : OpenPartialHomeomorph Z.S ℂ) (h : Circle ≃ₜ Circle) : Prop where
  hol : Z.IsHolChart ψ p
  lim : RayLim (fun z => φ (χ.symm z)) fun _ => p
  dir : RayLim (fun z => dirOf (ψ (φ (χ.symm z)))) fun θ => (h θ : ℂ)

/-- **The conditions P1 and P2 on one map `φ`**, with the pairs `{x, y}` for which `gl x y` holds replaced by the curves `Γ x y`, and the others mapped to the nodal pairs `{pt x, pt y}`. -/
structure PubMap (B : BuildingData H X) (B' : BuildingData H Z) (χ : X.S → OpenPartialHomeomorph X.S ℂ) (r : X.S → X.S → Circle) (φ : X.S → Z.S) (gl : X.S → X.S → Prop) (Γ : X.S → X.S → Circle → Z.S)
    (pt : X.S → Z.S) : Prop where
  smooth : ∀ q ∉ X.nodalPts, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ φ q
  immersive : ∀ q ∉ X.nodalPts, Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) φ q)
  injOn : InjOn φ X.nodalPtsᶜ
  neg_eq : B'.neg = φ '' B.neg
  mark_eq : B'.mark = φ '' B.mark
  pos_eq : B'.pos = φ '' B.pos
  gl_symm : ∀ x y, gl x y → gl y x
  curve : ∀ x y, s(x, y) ∈ X.nodes → gl x y → CurveAt (χ x) (χ y) (r x y) φ (Γ x y)
  node : ∀ x y, s(x, y) ∈ X.nodes → ¬ gl x y → ∃ ψ ψ' h h', SideAt (χ x) φ (pt x) ψ h ∧ SideAt (χ y) φ (pt y) ψ' h' ∧
    (B'.IsIface (pt x) (pt y) → ∀ θ v w, (∃ ρ : ℝ, 0 < ρ ∧ Z.dφ ψ (pt x) v = (ρ : ℂ) * h θ) → (∃ ρ : ℝ, 0 < ρ ∧ Z.dφ ψ' (pt y) w = (ρ : ℂ) * h' (r x y * θ⁻¹)) → (v, w) ∈ B'.angle (pt x) (pt y))
  /-- the nodal pairs of `Z` -/
  nodes_iff : ∀ p, p ∈ Z.nodes ↔ ∃ x y, s(x, y) ∈ X.nodes ∧ ¬ gl x y ∧ p = s(pt x, pt y)
  pt_inj : ∀ x y x' y', s(x, y) ∈ X.nodes → ¬ gl x y → s(x', y') ∈ X.nodes → ¬ gl x' y' → pt x = pt x' → x = x'
  /-- the image, the curves and the nodal points are disjoint and cover `Z` -/
  image_notMem : ∀ q ∉ X.nodalPts, φ q ∉ Z.nodalPts
  image_curve : ∀ q ∉ X.nodalPts, ∀ x y, s(x, y) ∈ X.nodes → gl x y → ∀ θ, φ q ≠ Γ x y θ
  curve_curve : ∀ x y x' y', s(x, y) ∈ X.nodes → gl x y → s(x', y') ∈ X.nodes → gl x' y' → ∀ θ θ', Γ x y θ = Γ x' y' θ' → s(x, y) = s(x', y')
  cover : ∀ p, p ∈ Z.nodalPts ∨ (∃ q ∉ X.nodalPts, φ q = p) ∨ ∃ x y, s(x, y) ∈ X.nodes ∧ gl x y ∧ ∃ θ, Γ x y θ = p

end One

/-! ## 3. Convergence -/

/-- Multiplication by `i`. -/
def mulIC : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ Complex.I

@[simp] theorem mulIC_apply (w : ℂ) : mulIC w = Complex.I * w := rfl

/-- **`φ_n^* j_n → j` in `C^∞` near `q`**: in each holomorphic coordinate at `q` the structures `A_n` which correspond to `j_n` converge to `i` with all derivatives. -/
def StrConvAt {X : NodedSurface} {Zn : ℕ → NodedSurface} (φ : ∀ n, X.S → (Zn n).S) (q : X.S) : Prop :=
  ∀ ψ, X.IsHolChart ψ q → ∃ A : ℕ → ℂ → ℂ →L[ℝ] ℂ,
    (∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 (0 : ℂ), ∀ w : ℂ, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (fun z => φ p.1 (ψ.symm z)) p.2 : ℂ →L[ℝ] E2) (A p.1 p.2 w) =
      (Zn p.1).j.J (φ p.1 (ψ.symm p.2)) ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (fun z => φ p.1 (ψ.symm z)) p.2 : ℂ →L[ℝ] E2) w)) ∧
    PointJetConv ⊤ atTop A (fun _ => mulIC) 0

/-- **Convergence `B_n → B` of buildings**, [BEHWZ], 4.5 and 7.3; see the beginning of the file for the differences to the text.  It is meant for a connected `B`, together with `IsPubBuilding B`. -/
structure PubLim {X : NodedSurface} {Zn : ℕ → NodedSurface} (B : BuildingData H X) (Bn : ∀ n, BuildingData H (Zn n)) where
  /-- the coordinates at the nodal points of `X` -/
  χ : X.S → OpenPartialHomeomorph X.S ℂ
  hol : ∀ x ∈ X.nodalPts, X.IsHolChart (χ x) x
  /-- the matching of the two circles at a pair, `θ ↔ r θ⁻¹` -/
  r : X.S → X.S → Circle
  r_symm : ∀ x y, r x y = r y x
  angle : ∀ x y, B.IsIface x y → AngleNum X (B.angle x y) (χ x) (χ y) x y (r x y)
  /-- the maps of the domains, the pairs which are replaced by curves, the curves, and the nodal points -/
  φ : ∀ n, X.S → (Zn n).S
  gl : ℕ → X.S → X.S → Prop
  Γ : ∀ n, X.S → X.S → Circle → (Zn n).S
  pt : ∀ n, X.S → (Zn n).S
  /-- P1 and P2 -/
  map : ∀ᶠ n in atTop, PubMap B (Bn n) χ r (φ n) (gl n) (Γ n) (pt n)
  /-- P3 -/
  E : Set X.S
  finite_E : E.Finite
  disjoint_E : Disjoint E X.nodalPts
  str : ∀ q ∉ X.nodalPts, q ∉ E → StrConvAt φ q
  /-- P4 -/
  u_lim : ∀ f : Q → ℝ, Continuous f → ∀ ε, 0 < ε → ∀ᶠ n in atTop, ∀ q ∉ X.nodalPts, q ∉ B.punct → |f ((Bn n).u (φ n q)) - f (B.u q)| ≤ ε
  /-- P5: the floor `j` of `B` lies in the floor `g j` of `B_n`; `s j n` is the shift of the floor `j`.  The map `g` comes from the construction in 10.2, where each level is treated separately; one `g` for all `n` is obtained after passing to a
  subsequence.  It is not in the text of 7.3. -/
  g : ℕ → ℕ
  g_zero : g 0 = 0
  g_succ : ∀ j < B.top, g (j + 1) = g j ∨ g (j + 1) = g j + 1
  g_top : ∀ᶠ n in atTop, (Bn n).top = g B.top
  floor_eq : ∀ᶠ n in atTop, ∀ q ∉ X.nodalPts, (Bn n).floor (φ n q) = g (B.floor q)
  s : ℕ → ℕ → ℝ
  a_lim : ∀ q ∉ X.nodalPts, q ∉ B.punct → Tendsto (fun p : ℕ × X.S => (Bn p.1).a (φ p.1 p.2) - s (B.floor q) p.1) (atTop ×ˢ 𝓝 q) (𝓝 (B.a q))

/-! ## 4. The constant sequence -/

/-- An angle has a number. -/
theorem exists_angleNum {X : NodedSurface} {A : Set (E2 × E2)} {x y : X.S} (hA : X.IsAngle x y A) {χ χ' : OpenPartialHomeomorph X.S ℂ} (hχ : X.IsHolChart χ x) (hχ' : X.IsHolChart χ' y) :
    ∃ r, AngleNum X A χ χ' x y r := by
  obtain ⟨v, w, hv, hw, rfl⟩ := hA
  obtain ⟨r₀, hr₀, θ₀, h0⟩ := hχ.exists_dir hv
  obtain ⟨r₁, hr₁, θ₁, h1⟩ := hχ'.exists_dir hw
  refine ⟨Circle.exp (-2 * Real.pi * (θ₀ + θ₁)), fun v' w' => ?_⟩
  rw [mem_angleClass_iff hχ hχ' hr₀ hr₁ h0 h1, Circle.coe_exp]
  push_cast; rfl

theorem strConvAt_id {X : NodedSurface} (q : X.S) : StrConvAt (Zn := fun _ => X) (fun _ => id) q := fun ψ hψ => by
  have hne : Nonempty X.S := ⟨q⟩
  have h0 : (0 : ℂ) ∈ ψ.target := hψ.2.1 ▸ ψ.map_source hψ.1
  have hψ' : HolChart X.j ψ := ⟨hψ.holChart.smooth, hψ.holChart.smooth_symm, hψ.holChart.holo⟩
  refine ⟨fun _ _ => mulIC, ?_, ⟨Eventually.of_forall fun p => contDiffAt_const, Eventually.of_forall fun y => contDiffAt_const, fun i _ => ?_⟩⟩
  · filter_upwards [tendsto_snd.eventually (ψ.open_target.mem_nhds h0)] with p hp w
    have h1 := hψ'.dci_I (ψ.map_target hp) w
    rw [dci, ψ.right_inv hp] at h1
    exact h1
  · exact ((contDiff_const (c := mulIC)).continuous_iteratedFDeriv (m := i) (by exact_mod_cast le_top)).continuousAt.tendsto.comp tendsto_snd

open Classical in
/-- **The constant sequence converges.** -/
def PubLim.refl [T2Space Q] {J : H.CompatibleJ} {X : NodedSurface} {B : BuildingData H X} (hB : B.IsPubBuilding J) : PubLim (Zn := fun _ => X) B fun _ => B :=
  let χ : X.S → OpenPartialHomeomorph X.S ℂ := fun x => (X.exists_isHolChart x).choose
  have hχ : ∀ x, X.IsHolChart (χ x) x := fun x => (X.exists_isHolChart x).choose_spec
  let R : X.S → X.S → Circle := fun x y => if h : B.IsIface x y then (exists_angleNum (hB.angle_iface x y h) (hχ x) (hχ y)).choose else 1
  have hR : ∀ x y, B.IsIface x y → AngleNum X (B.angle x y) (χ x) (χ y) x y (R x y) := fun x y h => by
    simp only [R, dif_pos h]; exact (exists_angleNum (hB.angle_iface x y h) (hχ x) (hχ y)).choose_spec
  have hR1 : ∀ x y, ¬ B.IsIface x y → R x y = 1 := fun x y h => dif_neg h
  have hno : ∀ x y, B.IsIface x y → ¬ B.IsIface y x := fun x y h h' => by have := h.2; have := h'.2; omega
  { χ := χ
    hol := fun x _ => hχ x
    r := fun x y => R x y * R y x
    r_symm := fun x y => mul_comm _ _
    angle := fun x y h => by rw [hR1 y x (hno x y h), mul_one]; exact hR x y h
    φ := fun _ => id
    gl := fun _ _ _ => False
    Γ := fun _ x _ _ => x
    pt := fun _ => id
    map := Eventually.of_forall fun n => by
      have hside : ∀ x, SideAt (Z := X) (χ x) id x (χ x) (Homeomorph.refl Circle) := fun x => by
        have h0 : (0 : ℂ) ∈ (χ x).target := (hχ x).2.1 ▸ (χ x).map_source (hχ x).1
        have hx : (χ x).symm 0 = x := by rw [← (hχ x).2.1]; exact (χ x).left_inv (hχ x).1
        have hz : ∀ θ : Circle, Tendsto (fun p : ℝ × Circle => (p.1 : ℂ) * (p.2 : ℂ)) (𝓝[>] 0 ×ˢ 𝓝 θ) (𝓝 0) := fun θ => by
          have h1 : ContinuousAt (fun p : ℝ × Circle => (p.1 : ℂ) * (p.2 : ℂ)) (0, θ) := by fun_prop
          have h2 := h1.tendsto
          simp only [Complex.ofReal_zero, zero_mul, nhds_prod_eq] at h2
          exact h2.mono_left (prod_mono nhdsWithin_le_nhds le_rfl)
        refine ⟨hχ x, fun θ => ?_, fun θ => ?_⟩
        · have h3 := ((χ x).continuousAt_symm h0).tendsto.comp (hz θ)
          rwa [hx] at h3
        · refine ((continuous_subtype_val.tendsto θ).comp tendsto_snd).congr' ?_
          filter_upwards [(hz θ).eventually ((χ x).open_target.mem_nhds h0), tendsto_fst.eventually self_mem_nhdsWithin] with p hp hp'
          simp only [id, comp_apply]
          rw [(χ x).right_inv hp]; exact (dirOf_mul hp' p.2).symm
      exact
      { smooth := fun q _ => contMDiffAt_id
        immersive := fun q _ => by rw [mfderiv_id]; exact injective_id
        injOn := injective_id.injOn
        neg_eq := (image_id _).symm
        mark_eq := (image_id _).symm
        pos_eq := (image_id _).symm
        gl_symm := fun _ _ h => h
        curve := fun _ _ _ h => h.elim
        node := fun x y _ _ => ⟨χ x, χ y, Homeomorph.refl _, Homeomorph.refl _, hside x, hside y, fun hi θ v w ⟨ρ, hρ, h1⟩ ⟨ρ', hρ', h2⟩ => by
          refine (hR x y hi v w).2 ⟨ρ * ρ', mul_pos hρ hρ', ?_⟩
          have h3 : (θ : ℂ) ≠ 0 := Circle.coe_ne_zero θ
          have h1 : X.dφ (χ x) x v = (ρ : ℂ) * θ := h1
          have h2 : X.dφ (χ y) y w = (ρ' : ℂ) * ((R x y * R y x * θ⁻¹ : Circle) : ℂ) := h2
          rw [hR1 y x (hno x y hi), mul_one] at h2
          rw [h1, h2]; push_cast; field_simp⟩
        nodes_iff := fun p => by
          constructor
          · intro hp
            induction p using Sym2.ind with
            | _ x y => exact ⟨x, y, hp, fun h => h, rfl⟩
          · rintro ⟨x, y, h, -, rfl⟩; exact h
        pt_inj := fun _ _ _ _ _ _ _ _ h => h
        image_notMem := fun _ h => h
        image_curve := fun _ _ _ _ _ h => h.elim
        curve_curve := fun _ _ _ _ _ h => h.elim
        cover := fun p => by
          by_cases h : p ∈ X.nodalPts
          · exact Or.inl h
          · exact Or.inr (Or.inl ⟨p, h, rfl⟩) }
    E := ∅
    finite_E := finite_empty
    disjoint_E := empty_disjoint _
    str := fun q _ _ => strConvAt_id q
    u_lim := fun f _ ε hε => Eventually.of_forall fun n q _ _ => by simpa using hε.le
    g := id
    g_zero := rfl
    g_succ := fun j _ => Or.inr rfl
    g_top := Eventually.of_forall fun _ => rfl
    floor_eq := Eventually.of_forall fun _ _ _ => rfl
    s := fun _ _ => 0
    a_lim := fun q _ hq => by
      simp only [sub_zero]
      exact (hB.smooth_a q hq).continuousAt.tendsto.comp tendsto_snd }

end SFT
