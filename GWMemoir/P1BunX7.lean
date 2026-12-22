import GWMemoir.P1BunX6
import GWMemoir.P1BunX3

/-!
# The far parts: transports, a change of target and a pull-back

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.55,
pp. 57–60), Lemma 3.17 (pp. 72–74) and §4 (pp. 101–121).  For sections `ξ`, `ξ'` along the identity
of `S²`, `e = ex(ξ)`, `e' = ex(ξ')`, a holomorphic automorphism `g`, a smooth function `Ω` and a
diffeomorphism `D` the map

`ν ↦ Ω · Γ(ξ')⁻¹ ∘ dg ∘ retr ∘ D^*(ι ∘ Γ(ξ) ∘ ν)`,   `dg` at `g⁻¹(e'(y))`,

takes forms along the identity to forms along the identity.  Where `g ∘ e ∘ D = e'` it is the
transport of the form `ζ = Γ(ξ) ν` along `e` to the form `dg ∘ D^*ζ` along `e'`.  It is sc-smooth in
`ξ`, `ξ'`, the parameter of `D` and `ν`.

* `p1bx7In`, `p1bx7Out`: the two coefficients, with their values;
* `p1bx7F`: the map on forms;
* **`p1bx7_exists_far`**: it is given near a point by a family of fibre maps.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

local notation "S2D" => Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞

/-! ## 1. The coefficients -/

section Co

variable {d : ℕ} (zi : S2) (ε : ℝ) (g : HolAutS2) (Ω : S2 → ℝ)

/-- **`ι ∘ Γ`**, with values in `ℝ³`, read at the beginning in the chart at `z_i`. -/
def p1bx7In (q : P1BvArg d) : E2 →L[ℝ] E3 :=
  (fderiv ℝ (s2Inc zi) (s2E zi (p1bvXc zi ε q))).comp (s2Gam jStd zi (p1bvXc zi ε q))

/-- **`Ω · Γ⁻¹ ∘ dg ∘ retr`** at `g⁻¹(e)`, read at the end in the chart at `z_i`. -/
def p1bx7Out (q : P1BvArg d) : E3 →L[ℝ] E2 :=
  Ω ((extChartAt 𝓘(ℝ, E2) zi).symm (sphere3.place zi ε q.1)) •
    (p1btaGm jStd zi (p1bvXc zi ε q)).comp
      (p1bvAmb (fun q : (Fin d → ℝ) × S2 => g.φ q.2) (0, (g.ψ (p1bvE zi ε q) : E3)))

variable {zi ε g Ω} {q : P1BvArg d}

lemma p1bx7In_smooth (h : p1bvXc zi ε q ∈ s2Dom zi) : ContDiffAt ℝ ∞ (p1bx7In (d := d) zi ε) q := by
  have hx := (contDiff_p1bvXc (d := d) (zi := zi) (ε := ε)).contDiffAt (x := q)
  have h1 : ContDiffAt ℝ ∞ (fun q : P1BvArg d => s2Gam jStd zi (p1bvXc zi ε q)) q :=
    ContDiffAt.comp (g := s2Gam jStd zi) (f := p1bvXc (d := d) zi ε) q
      ((contDiffOn_s2Gam jStd zi).contDiffAt ((isOpen_s2Dom zi).mem_nhds h)) hx
  have h2 : ContDiffAt ℝ ∞ (fun q : P1BvArg d => s2E zi (p1bvXc zi ε q)) q :=
    ContDiffAt.comp (g := s2E zi) (f := p1bvXc (d := d) zi ε) q
      ((contDiffOn_s2E zi).contDiffAt ((isOpen_s2Dom zi).mem_nhds h)) hx
  exact (ContDiffAt.comp q ((contDiff_s2Inc zi).fderiv_right (m := ∞) (by simp)).contDiffAt
    h2).clm_comp h1

lemma p1bx7Out_smooth (hΩ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ Ω)
    (h : p1bvXc zi ε q ∈ s2Good jStd zi) :
    ContDiffAt ℝ ∞ (p1bx7Out (d := d) zi ε g Ω) q := by
  have h1 : ContDiffAt ℝ ∞ (fun q : P1BvArg d => p1btaGm jStd zi (p1bvXc zi ε q)) q :=
    ContDiffAt.comp q ((p1bta_contDiffOn_Gm jStd zi).contDiffAt (isOpen_s2Good.mem_nhds h))
      contDiff_p1bvXc.contDiffAt
  have hy : ContMDiffAt 𝓘(ℝ, P1BvArg d) 𝓘(ℝ, E2) ∞
      (fun q : P1BvArg d => (extChartAt 𝓘(ℝ, E2) zi).symm (sphere3.place zi ε q.1)) q :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) q (contMDiff_s2_symm zi _)
      ((contDiff_place (X := sphere3) zi ε).comp contDiff_fst).contMDiff.contMDiffAt
  have h0 : ContDiffAt ℝ ∞ (fun q : P1BvArg d =>
      Ω ((extChartAt 𝓘(ℝ, E2) zi).symm (sphere3.place zi ε q.1))) q :=
    contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) q (hΩ _) hy)
  have h2 : ContMDiffAt 𝓘(ℝ, P1BvArg d) 𝓘(ℝ, E2) ∞ (fun q => g.ψ (p1bvE (d := d) zi ε q)) q :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) q (g.smooth_ψ _) p1bvE_smooth
  refine h0.smul (h1.clm_comp ?_)
  exact ContDiffAt.comp (g := p1bvAmb (fun q : (Fin d → ℝ) × S2 => g.φ q.2))
    (f := fun q : P1BvArg d => ((0 : Fin d → ℝ), (g.ψ (p1bvE zi ε q) : E3))) q
    (p1bvAmb_smooth ((g.smooth_φ _).comp _ contMDiffAt_snd)) (contDiffAt_const.prodMk (p1bv_coe h2))

variable (g Ω) in
/-- `Γ(ξ)⁻¹ ∘ dg ∘ retr` at `g⁻¹(ex ξ)`, times `Ω`. -/
def p1bx7L (ξ : Section E2 sphere3) (y : S2) : E3 →L[ℝ] E2 :=
  Ω y • (Ring.inverse (ncM_localAddition.transport jStd (ncMU y) (ξ y))).comp
    ((retrD (ncM_localAddition.ex ⟨ncMU y, ξ y⟩)).comp
      (p1bvAmb (fun q : (Fin 1 → ℝ) × S2 => g.φ q.2)
        (0, (g.ψ (ncM_localAddition.ex ⟨ncMU y, ξ y⟩) : E3))))

/-- `ι ∘ Γ(ξ)`. -/
def p1bx7K (ξ : Section E2 sphere3) (y : S2) : E2 →L[ℝ] E3 :=
  (incD (ncM_localAddition.ex ⟨ncMU y, ξ y⟩)).comp
    (ncM_localAddition.transport jStd (ncMU y) (ξ y))

/-- `L (ι v) = Ω Γ⁻¹ dg v`. -/
lemma p1bx7L_incD (ξ : Section E2 sphere3) {y w : S2}
    (hw : g.φ w = ncM_localAddition.ex ⟨ncMU y, ξ y⟩) (v : E2) :
    p1bx7L g Ω ξ y (incD w v) = Ω y • Ring.inverse (ncM_localAddition.transport jStd (ncMU y) (ξ y))
      (g.d w v) := by
  have hw' : g.ψ (ncM_localAddition.ex ⟨ncMU y, ξ y⟩) = w := by rw [← hw, g.left]
  have h1 : p1bvAmb (fun q : (Fin 1 → ℝ) × S2 => g.φ q.2) (0, (w : E3)) (incD w v) =
      incD (g.φ w) (g.d w v) :=
    p1bvAmb_incD (Φ := fun q : (Fin 1 → ℝ) × S2 => g.φ q.2)
      ((g.smooth_φ w).mdifferentiableAt (by simp)) v
  change Ω y • Ring.inverse (ncM_localAddition.transport jStd (ncMU y) (ξ y))
    (retrD (ncM_localAddition.ex ⟨ncMU y, ξ y⟩) (p1bvAmb (fun q : (Fin 1 → ℝ) × S2 => g.φ q.2)
      (0, (g.ψ (ncM_localAddition.ex ⟨ncMU y, ξ y⟩) : E3)) (incD w v))) = _
  rw [hw', h1, ← hw, retrD_incD]

variable (l : Fin 1 → ℝ) (ξ : Section E2 sphere3) (p : ℝ × ℝ)

local notation "yp" => p1bt9y zi ε p

lemma p1bx7In_pt (hdom : p1bvXc zi ε (p1bvPt l ξ zi ε p) ∈ s2Dom zi) (v : E2) :
    p1bx7In zi ε (p1bvPt l ξ zi ε p) v =
      p1bx7K ξ yp (tangentCoordChange 𝓘(ℝ, E2) zi yp yp v) := by
  change fderiv ℝ (s2Inc zi) (s2E zi (p1bvXc zi ε (p1bvPt l ξ zi ε p)))
    (s2Gam jStd zi (p1bvXc zi ε (p1bvPt l ξ zi ε p)) v) = _
  rw [fderiv_s2Inc, s2E_symm zi hdom, s2Gam_eq jStd zi hdom]
  have e : p1bvE zi ε (p1bvPt l ξ zi ε p) = ncM_localAddition.ex ⟨ncMU yp, ξ yp⟩ :=
    s2Ex_s2C zi ξ _
  change incD (p1bvE zi ε (p1bvPt l ξ zi ε p)) (tangentCoordChange 𝓘(ℝ, E2) zi
    (p1bvE zi ε (p1bvPt l ξ zi ε p)) (p1bvE zi ε (p1bvPt l ξ zi ε p))
      (tangentCoordChange 𝓘(ℝ, E2) (p1bvE zi ε (p1bvPt l ξ zi ε p)) zi
        (p1bvE zi ε (p1bvPt l ξ zi ε p))
        (ncM_localAddition.transport jStd yp (tangentCoordChange 𝓘(ℝ, E2) zi yp yp
          (s2C zi ξ (p1bvPl zi ε p))) (tangentCoordChange 𝓘(ℝ, E2) zi yp yp v)))) = _
  refine (congrArg (incD _) (s2_tcc_inv zi (p1bvE zi ε (p1bvPt l ξ zi ε p)) hdom _)).trans ?_
  rw [e]
  exact congrArg (fun c => incD _ (ncM_localAddition.transport jStd yp c
    (tangentCoordChange 𝓘(ℝ, E2) zi yp yp v))) (s2C_tcc zi ξ _)

lemma p1bx7Out_pt (hdom : p1bvXc zi ε (p1bvPt l ξ zi ε p) ∈ s2Dom zi) (v : E3) :
    p1bx7Out zi ε g Ω (p1bvPt l ξ zi ε p) v =
      tangentCoordChange 𝓘(ℝ, E2) yp zi yp (p1bx7L g Ω ξ yp v) := by
  have e : p1bvE zi ε (p1bvPt l ξ zi ε p) = ncM_localAddition.ex ⟨ncMU yp, ξ yp⟩ :=
    s2Ex_s2C zi ξ _
  change Ω yp • p1btaGm jStd zi (p1bvXc zi ε (p1bvPt l ξ zi ε p)) (p1bvAmb _
    (0, (g.ψ (p1bvE zi ε (p1bvPt l ξ zi ε p)) : E3)) v) = _
  rw [e]
  refine Eq.trans ?_ (map_smul (tangentCoordChange 𝓘(ℝ, E2) yp zi yp) (Ω yp) _).symm
  exact congrArg (Ω yp • ·) (p1bta_Gm_apply jStd zi ξ hdom _)

variable {As : SectionAtlas (E := E2) sphere3 ncMU} (i : Fin As.nd)

/-- The argument of the coefficients in the disc `i`. -/
def p1bx7Q (As : SectionAtlas (E := E2) sphere3 ncMU) (ξ : Section E2 sphere3) (p : ℝ × ℝ)
    (i : Fin As.nd) : P1BvArg 1 := (p, fun _ => 1, p1bvRd As ξ i p)

set_option maxRecDepth 4000 in
lemma p1bx7In_rd
    (hdom : p1bvXc (As.center i) (As.ε i) (p1bx7Q As ξ p i) ∈ s2Dom (As.center i)) (v : E2) :
    p1bx7In (As.center i) (As.ε i) (p1bx7Q As ξ p i) v =
      p1bx7K ξ (sphere3.discPt (As.center i) (As.ε i) p : S2) (tangentCoordChange 𝓘(ℝ, E2)
        (As.center i) (sphere3.discPt (As.center i) (As.ε i) p : S2)
          (sphere3.discPt (As.center i) (As.ε i) p : S2) v) :=
  p1bx7In_pt (zi := As.center i) (ε := As.ε i) (fun _ => 1) ξ p hdom v

lemma p1bx7Out_rd
    (hdom : p1bvXc (As.center i) (As.ε i) (p1bx7Q As ξ p i) ∈ s2Dom (As.center i)) (v : E3) :
    p1bx7Out (As.center i) (As.ε i) g Ω (p1bx7Q As ξ p i) v =
      tangentCoordChange 𝓘(ℝ, E2) (sphere3.discPt (As.center i) (As.ε i) p : S2) (As.center i)
        (sphere3.discPt (As.center i) (As.ε i) p : S2)
        (p1bx7L g Ω ξ (sphere3.discPt (As.center i) (As.ε i) p : S2) v) :=
  p1bx7Out_pt (zi := As.center i) (ε := As.ε i) (fun _ => 1) ξ p hdom v

end Co

/-! ## 2. The map on forms -/

/-- **`ν ↦ Ω · Γ(ξ')⁻¹ ∘ dg ∘ D^*(Γ(ξ) ∘ ν)`.** -/
def p1bx7F (g : HolAutS2) (Ω : S2 → ℝ) (D : S2D) (ξ ξ' : Section E2 sphere3)
    (ν : Form E2 sphere3) : Form E2 sphere3 :=
  p1bvMl (p1bx7L g Ω ξ') (zwPull D (p1bvMl (p1bx7K ξ) ν))

/-- **The value** where `g(ex ξ (D y)) = ex ξ' (y)`. -/
lemma p1bx7F_apply {g : HolAutS2} {Ω : S2 → ℝ} {D : S2D} {ξ ξ' : Section E2 sphere3}
    (ν : Form E2 sphere3) {y : S2} (h : Ω y ≠ 0 →
      g.φ (ncM_localAddition.ex ⟨ncMU (D y), ξ (D y)⟩) = ncM_localAddition.ex ⟨ncMU y, ξ' y⟩)
    (v : E2) :
    p1bx7F g Ω D ξ ξ' ν y v = Ω y • Ring.inverse (ncM_localAddition.transport jStd (ncMU y) (ξ' y))
      (g.d (ncM_localAddition.ex ⟨ncMU (D y), ξ (D y)⟩)
        (ncM_localAddition.transport jStd (ncMU (D y)) (ξ (D y))
          (ν (D y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) D y v)))) := by
  by_cases h0 : Ω y = 0
  · change Ω y • (_ : E2) = _
    rw [h0, zero_smul, zero_smul]
  · exact p1bx7L_incD ξ' (h h0) _

/-- **It is anti-linear along the identity**, for `ν` anti-linear and `D` holomorphic. -/
theorem p1bx7F_anti {g : HolAutS2} {Ω : S2 → ℝ} {D : S2D} {ξ ξ' : Section E2 sphere3}
    (hD : ∀ y : S2, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) D y).comp (jStdMap y) =
      (jStdMap (D y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) D y))
    (hS : ∀ y : S2, IsUnit (ncM_localAddition.transport jStd (ncMU y) (ξ' y)))
    (h : ∀ y, Ω y ≠ 0 →
      g.φ (ncM_localAddition.ex ⟨ncMU (D y), ξ (D y)⟩) = ncM_localAddition.ex ⟨ncMU y, ξ' y⟩)
    {ν : Form E2 sphere3} (hν : IsAntiOff jStd sphere3 ncMU ν) :
    IsAntiOff jStd sphere3 ncMU (p1bx7F g Ω D ξ ξ' ν) := by
  intro y hy
  change S2 at y
  refine (NodalSurface.mem_antiLinearForms _ _).2 fun v => ?_
  have hval := p1bx7F_apply (D := D) (ξ := ξ) (ξ' := ξ') ν (h y)
  refine (congrArg (jStd.J y) (hval v)).trans (Eq.trans ?_
    (congrArg (fun r : E2 => -r) (hval (jStdMap y v))).symm)
  by_cases h0 : Ω y = 0
  · rw [h0]; simp
  set w : S2 := ncM_localAddition.ex ⟨ncMU (D y), ξ (D y)⟩ with hw
  set v' : E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) D y v
  have e1 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) D y (jStdMap y v) = jStdMap (D y) v' :=
    congrArg (fun T : E2 →L[ℝ] E2 => T v) (hD y)
  have e2 : jStd.J (D y) (ν (D y) v') = -(ν (D y) (jStdMap (D y) v')) :=
    (NodalSurface.mem_antiLinearForms _ _).1
      (hν (D y) fun q hq => absurd hq (notMem_empty q)) v'
  have e3 : ∀ u : E2, ncM_localAddition.transport jStd (ncMU (D y)) (ξ (D y)) (jStd.J (D y) u) =
      jStd.J w (ncM_localAddition.transport jStd (ncMU (D y)) (ξ (D y)) u) := fun u =>
    congrArg (fun T : E2 →L[ℝ] E2 => T u)
      (ncM_localAddition.transport_comp_J jStd (ncMU (D y)) (ξ (D y)))
  have e4 : ∀ u : E2, g.d w (jStd.J w u) = jStd.J (g.φ w) (g.d w u) := fun u => (g.holo w u).symm
  have e5 : ∀ u : E2, Ring.inverse (ncM_localAddition.transport jStd (ncMU y) (ξ' y))
      (jStd.J (g.φ w) u) =
      jStd.J y (Ring.inverse (ncM_localAddition.transport jStd (ncMU y) (ξ' y)) u) := fun u => by
    rw [h y h0]
    exact (p1bta_inv_comm jStd ξ' y (hS y) u).symm
  rw [e1, ← neg_eq_iff_eq_neg.2 e2, map_smul, ← e5, ← e4, ← e3]
  simp only [map_neg, smul_neg, neg_neg]

/-! ## 3. The family of fibre maps -/

section Fam

variable {As : SectionAtlas (E := E2) sphere3 ncMU} (hAs : DiscsInCharts As)
  (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs)
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {W : ScBanach}
  {Pa : Type} [NormedAddCommGroup Pa] [NormedSpace ℝ Pa] [FiniteDimensional ℝ Pa]

local notation "FS" => s2FibSc jStd hAs δs h0s hmonos
local notation "CX" => p1buCX As 1 δs h0s hmonos
local notation "repS" => IsRep (A := As) (δ := δs) (h0 := h0s) (hmono := hmonos)

/-- The readings of `ξ₀` are in the domain of the transports. -/
def P1bx7Sm (As : SectionAtlas (E := E2) sphere3 ncMU) (ξ₀ : Section E2 sphere3) : Prop :=
  ∀ i, ∀ p ∈ closedDisc, (p1bvPl (As.center i) (As.ε i) p, p1bvRd As ξ₀ i p) ∈
    s2Good jStd (As.center i)

set_option maxRecDepth 4000 in
/-- **The far part near a point is given by a family of fibre maps.** -/
theorem p1bx7_exists_far (GS : GlueData As) {u₀ : (parDom V W) 0} {G : Set ((parDom V W) 0)}
    (hG : IsOpen G) (hu₀ : u₀ ∈ G) {m m' : (parDom V W) 0 → (CX) 0}
    (hm : IsScSmooth (E := parDom V W) (F := CX) G m)
    (hm' : IsScSmooth (E := parDom V W) (F := CX) G m')
    {ξ ξ' : (parDom V W) 0 → Section E2 sphere3}
    (hl : ∀ u, ((m u).1 : Fin 1 → ℝ) = fun _ => 1) (hl' : ∀ u, ((m' u).1 : Fin 1 → ℝ) = fun _ => 1)
    (hc : ∀ u ∈ G, IsContSection ncMU (ξ u) ∧ repS (ξ u) (m u).2)
    (hc' : ∀ u ∈ G, IsContSection ncMU (ξ' u) ∧ repS (ξ' u) (m' u).2)
    (hs : P1bx7Sm As (ξ u₀)) (hs' : P1bx7Sm As (ξ' u₀))
    (g : HolAutS2) {Ω : S2 → ℝ} (hΩ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ Ω)
    {Λ : Set Pa} (hΛ : IsOpen Λ) {Nf : Pa × S2 → S2}
    (hNf : ∀ κ ∈ Λ, ∀ y, ContMDiffAt (𝓘(ℝ, Pa).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ Nf (κ, y))
    {D : Pa → S2D} (hD : ∀ κ ∈ Λ, ∀ y, D κ y = Nf (κ, y))
    {κ : (parDom V W) 0 → Pa} (hκ : IsScSmooth (E := parDom V W) (F := ScBanach.const Pa) G κ)
    (hκ₀ : κ u₀ ∈ Λ) :
    ∃ G' : Set ((parDom V W) 0), IsOpen G' ∧ u₀ ∈ G' ∧ G' ⊆ G ∧ MapsTo κ G' Λ ∧
      ∃ R : (parDom V W) 0 → (FS) 0 →L[ℝ] (FS) 0, P1BvFib G' R ∧
        ∀ u ∈ G', ∀ (ν : Form E2 sphere3) (w : (FS) 0),
          IsAntiOff jStd sphere3 ncMU (p1bx7F g Ω (D (κ u)) (ξ u) (ξ' u) ν) →
          IsFormRep (A := As) (δ := δs) (h0 := h0s) (hmono := hmonos) ν w.1 →
          IsFormRep (A := As) (δ := δs) (h0 := h0s) (hmono := hmonos)
            (p1bx7F g Ω (D (κ u)) (ξ u) (ξ' u) ν) (R u w).1 := by
  have h1 : (fun _ => 1 : Fin 1 → ℝ) ≠ 0 := fun e => one_ne_zero (congrFun e 0)
  obtain ⟨g₁, e₁, he₁, H₁⟩ := p1bv_exists_coef (E' := E2) (E'' := E3) hAs (hc u₀ hu₀).1 h1
    (f := fun i => p1bx7In (As.center i) (As.ε i))
    (Ω := fun i => p1bvXc (As.center i) (As.ε i) ⁻¹' s2Good jStd (As.center i))
    (fun i => isOpen_s2Good.preimage contDiff_p1bvXc.continuous)
    (fun i q hq => (p1bx7In_smooth (s2Good_sub jStd _ hq)).contDiffWithinAt) hs
  obtain ⟨g₂, e₂, he₂, H₂⟩ := p1bv_exists_coef (E' := E3) (E'' := E2) hAs (hc' u₀ hu₀).1 h1
    (f := fun i => p1bx7Out (As.center i) (As.ε i) g Ω)
    (Ω := fun i => p1bvXc (As.center i) (As.ε i) ⁻¹' s2Good jStd (As.center i))
    (fun i => isOpen_s2Good.preimage contDiff_p1bvXc.continuous)
    (fun i q hq => (p1bx7Out_smooth hΩ hq).contDiffWithinAt) hs'
  obtain ⟨B, hB, hκB, hBΛ, T, hT, rT⟩ := p1bxPf_exists_formFam (X := sphere3) rfl
    sphere3_chartsOnto (q₀ := (0 : E3)) (u := fun _ => (0 : E3)) (fun _ => rfl) hΛ hNf hD
    (p1nsCst E3 As) δs h0s hmonos hκ₀
  have hFs : FormsDense jStd As δs h0s hmonos := ncM_formsDense δs h0s hmonos jStd As hAs
  obtain ⟨P, hP⟩ := p1bu1_exists_fibProj (X := sphere3) rfl sphere3_chartsOnto contMDiff_ncMU jStd
    As hAs δs h0s hmonos hFs
  have hcκ : ContinuousOn κ G := hκ.isSc1.isSc0.continuousOn_base
  have hcm : ContinuousOn m G := hm.isSc1.isSc0.continuousOn_base
  have hcm' : ContinuousOn m' G := hm'.isSc1.isSc0.continuousOn_base
  set G' : Set ((parDom V W) 0) := G ∩ ((fun u => (κ u, m u, m' u)) ⁻¹'
    {q : Pa × (CX) 0 × (CX) 0 | q.1 ∈ B ∧ ‖q.2.1.2 - (m u₀).2‖ * (s2SupK As + 1) < e₁ ∧
      ‖q.2.2.2 - (m' u₀).2‖ * (s2SupK As + 1) < e₂}) with hG'
  have hG'o : IsOpen G' := by
    refine ContinuousOn.isOpen_inter_preimage (hcκ.prodMk (hcm.prodMk hcm')) hG ?_
    have o₁ : IsOpen {q : Pa × (CX) 0 × (CX) 0 | q.1 ∈ B} := hB.preimage continuous_fst
    have o₂ : IsOpen {q : Pa × (CX) 0 × (CX) 0 |
        ‖q.2.1.2 - (m u₀).2‖ * (s2SupK As + 1) < e₁} :=
      isOpen_lt ((((continuous_snd.comp (continuous_fst.comp continuous_snd)).sub
        continuous_const).norm).mul continuous_const) continuous_const
    have o₃ : IsOpen {q : Pa × (CX) 0 × (CX) 0 |
        ‖q.2.2.2 - (m' u₀).2‖ * (s2SupK As + 1) < e₂} :=
      isOpen_lt ((((continuous_snd.comp (continuous_snd.comp continuous_snd)).sub
        continuous_const).norm).mul continuous_const) continuous_const
    exact o₁.inter (o₂.inter o₃)
  have hu₀' : u₀ ∈ G' := by
    refine ⟨hu₀, hκB, ?_, ?_⟩
    · change ‖(m u₀).2 - (m u₀).2‖ * _ < e₁
      rw [sub_self, norm_zero, zero_mul]; exact he₁
    · change ‖(m' u₀).2 - (m' u₀).2‖ * _ < e₂
      rw [sub_self, norm_zero, zero_mul]; exact he₂
  have hG'G : G' ⊆ G := inter_subset_left
  have hd' : IsScDomain (parDom V W) G' := (relOpen_of_isOpen hG'o).isScDomain
  refine ⟨G', hG'o, hu₀', hG'G, fun u hu => hBΛ hu.2.1, fun u =>
    (P 0).comp ((p1buC_clm g₂ hAs GS δs h0s hmonos (m' u)).comp ((T (κ u) 0).comp
      ((p1buC_clm (E' := E2) g₁ hAs GS δs h0s hmonos (m u)).comp (p1ncbIncl hFs 0)))), ?_,
    fun u hu ν w hν hw => ?_⟩
  · refine P1BvFib.comp hG'o (P1BvFib.op hG'o P) (P1BvFib.comp hG'o
      (P1BvFib.coef g₂ hAs GS δs h0s hmonos hG'o (hm'.of_subset hd' hG'G)) (P1BvFib.comp hG'o
        (p1by_fib_par hG'o hB hT (hκ.of_subset hd' hG'G) fun u hu => hu.2.1) (P1BvFib.comp hG'o
          (P1BvFib.coef (E' := E2) g₁ hAs GS δs h0s hmonos hG'o (hm.of_subset hd' hG'G))
          (P1BvFib.op hG'o (p1ncbIncl hFs)))))
  · obtain ⟨c1, c2⟩ := hc u (hG'G hu)
    obtain ⟨c1', c2'⟩ := hc' u (hG'G hu)
    have hz : ∀ e : ℝ, 0 < e → ‖(fun _ => 1 : Fin 1 → ℝ) - fun _ => 1‖ < e := fun e he => by
      rw [sub_self, norm_zero]; exact he
    have f1 := p1bv_coef_rep_cst (E'' := E3) (hA := hAs) (G := GS) (L := p1bx7K (ξ u)) c2
      (fun _ => 1) (fun i p hp k l => by
        obtain ⟨k1, k2⟩ := H₁ i p hp (fun _ => 1) (p1bvRd As (ξ u) i p) (hz _ he₁)
          (p1bv_near c1 (hc u₀ hu₀).1 c2 (hc u₀ hu₀).2 hu.2.2.1 i hp)
        exact (k2 k l).trans (congrArg (crd k)
          (p1bx7In_rd (ξ u) p i (s2Good_sub jStd _ k1) _))) hw
    have em : m u = ((((fun _ => 1 : Fin 1 → ℝ), (m u).2)) : (CX) 0) := Prod.ext (hl u) rfl
    have em' : m' u = ((((fun _ => 1 : Fin 1 → ℝ), (m' u).2)) : (CX) 0) := Prod.ext (hl' u) rfl
    replace f1 := (congrArg (fun q : (CX) 0 => IsFormRep (A := p1nsCst E3 As) (δ := δs)
      (h0 := h0s) (hmono := hmonos) (p1bvMl (p1bx7K (ξ u)) ν)
      (p1buC_clm (E' := E2) g₁ hAs GS δs h0s hmonos q w.1)) em.symm).mp f1
    have f2 := rT (κ u) hu.2.1 _ _ f1
    have f3 := p1bv_coef_rep_id (hA := hAs) (G := GS) (L := p1bx7L g Ω (ξ' u)) c2' (fun _ => 1)
      (fun i p hp k l => by
        obtain ⟨k1, k2⟩ := H₂ i p hp (fun _ => 1) (p1bvRd As (ξ' u) i p) (hz _ he₂)
          (p1bv_near c1' (hc' u₀ hu₀).1 c2' (hc' u₀ hu₀).2 hu.2.2.2 i hp)
        exact (k2 k l).trans (congrArg (crd k)
          (p1bx7Out_rd (ξ' u) p i (s2Good_sub jStd _ k1) _))) f2
    replace f3 := (congrArg (fun q : (CX) 0 => IsFormRep (A := As) (δ := δs)
      (h0 := h0s) (hmono := hmonos) (p1bx7F g Ω (D (κ u)) (ξ u) (ξ' u) ν)
      (p1buC_clm g₂ hAs GS δs h0s hmonos q (T (κ u) 0
        (p1buC_clm (E' := E2) g₁ hAs GS δs h0s hmonos (m u) w.1)))) em'.symm).mp f3
    have hmem := formsSub_le jStd As δs h0s hmonos ⟨_, hν, f3⟩
    have hp := congrArg Subtype.val (hP _ hmem)
    exact (congrArg (fun r => IsFormRep (A := As) (δ := δs) (h0 := h0s) (hmono := hmonos)
      (p1bx7F g Ω (D (κ u)) (ξ u) (ξ' u) ν) r) hp).mpr f3

end Fam

end GWMemoir
