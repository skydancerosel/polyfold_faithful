import GWMemoir.P1BunR1
import GWMemoir.P1BunWa2
import GWMemoir.P1BunU2
import GWMemoir.P1Hd1

/-!
# The far parts for a change of target depending on the parameter and on the point

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.55,
pp. 57–60), Lemma 3.17 (pp. 72–74) and §4 (pp. 101–121), for charts at the centres
`y ↦ M_{c(y)}(u₀(y))`.  Between two such charts the change of the target is a holomorphic
automorphism `g_{λ,y}` which depends on parameters `λ` and on the point `y`.

* **`P1hnTg`**: a family of automorphisms `g_{λ,y}`, smooth in all variables; `p1hnTg_of`: the
  family `M_{c'(y)}⁻¹ ∘ M_{c(λ,y)}`; `p1hnTg_const`, `p1hnTg_mob`;
* `p1hnL`, `p1hnF`: the map `ν ↦ Ω · Γ(ξ')⁻¹ ∘ dg_y ∘ D^*(Γ(ξ) ∘ ν)` on forms; `p1hnF_anti`;
* `p1hnOut`: its coefficient, smooth also in `λ`;
* **`p1hn_exists_far`**: near a point it is given by a family of fibre maps.  The function `Ω` may
  depend on the parameters as well.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

local notation "S2D" => Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞

/-! ## 1. Families of automorphisms of the target -/

section Tg

variable {Pg : Type} [NormedAddCommGroup Pg] [NormedSpace ℝ Pg]

/-- **A family of automorphisms `g_{λ,y}` of `S²`**, smooth in the parameter `λ ∈ Λ`, the point `y`
and the value, together with its inverse. -/
structure P1hnTg (Λ : Set Pg) (gf : Pg → S2 → HolAutS2) : Prop where
  φ : ∀ l ∈ Λ, ∀ y w, ContMDiffAt (𝓘(ℝ, Pg).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E2))) 𝓘(ℝ, E2) ∞
    (fun q : Pg × S2 × S2 => (gf q.1 q.2.1).φ q.2.2) (l, y, w)
  ψ : ∀ l ∈ Λ, ∀ y w, ContMDiffAt (𝓘(ℝ, Pg).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E2))) 𝓘(ℝ, E2) ∞
    (fun q : Pg × S2 × S2 => (gf q.1 q.2.1).ψ q.2.2) (l, y, w)

/-- One automorphism as a family. -/
theorem p1hnTg_const (Λ : Set Pg) (g : HolAutS2) : P1hnTg Λ fun _ _ => g where
  φ := fun l _ y w => ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (l, y, w) (g.smooth_φ w)
    (contMDiffAt_snd.comp (l, y, w) contMDiffAt_snd)
  ψ := fun l _ y w => ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (l, y, w) (g.smooth_ψ w)
    (contMDiffAt_snd.comp (l, y, w) contMDiffAt_snd)

lemma P1hnTg.mono {Λ Λ' : Set Pg} {gf : Pg → S2 → HolAutS2} (H : P1hnTg Λ gf) (h : Λ' ⊆ Λ) :
    P1hnTg Λ' gf :=
  ⟨fun l hl => H.φ l (h hl), fun l hl => H.ψ l (h hl)⟩

/-- A family with a further change of the point: `g_{λ, f(y)}`. -/
theorem P1hnTg.comp_pt {Λ : Set Pg} {gf : Pg → S2 → HolAutS2} (H : P1hnTg Λ gf) {f : S2 → S2}
    (hf : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ f) : P1hnTg Λ fun l y => gf l (f y) := by
  have h : ∀ l y w, ContMDiffAt (𝓘(ℝ, Pg).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E2)))
      (𝓘(ℝ, Pg).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E2))) ∞
      (fun q : Pg × S2 × S2 => (q.1, f q.2.1, q.2.2)) (l, y, w) := fun l y w =>
    contMDiffAt_fst.prodMk ((ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (l, y, w) (hf y)
      (contMDiffAt_fst.comp (l, y, w) contMDiffAt_snd)).prodMk
        (contMDiffAt_snd.comp (l, y, w) contMDiffAt_snd))
  exact ⟨fun l hl y w => ContMDiffAt.comp (l, y, w) (H.φ l hl (f y) w) (h l y w),
    fun l hl y w => ContMDiffAt.comp (l, y, w) (H.ψ l hl (f y) w) (h l y w)⟩

/-- A family over a further parameter space: `g_{f(μ), y}`. -/
theorem P1hnTg.comp_par {Pg' : Type} [NormedAddCommGroup Pg'] [NormedSpace ℝ Pg'] {Λ : Set Pg}
    {gf : Pg → S2 → HolAutS2} (H : P1hnTg Λ gf) {f : Pg' → Pg} {Λ' : Set Pg'}
    (hf : ∀ l ∈ Λ', ContDiffAt ℝ ∞ f l) (hm : MapsTo f Λ' Λ) : P1hnTg Λ' fun l y => gf (f l) y := by
  have h : ∀ l ∈ Λ', ∀ y w, ContMDiffAt (𝓘(ℝ, Pg').prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E2)))
      (𝓘(ℝ, Pg).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E2))) ∞
      (fun q : Pg' × S2 × S2 => (f q.1, q.2)) (l, y, w) := fun l hl y w =>
    (ContMDiffAt.comp (I' := 𝓘(ℝ, Pg')) (l, y, w) (hf l hl).contMDiffAt contMDiffAt_fst).prodMk
      contMDiffAt_snd
  exact ⟨fun l hl y w => ContMDiffAt.comp (l, y, w) (H.φ _ (hm hl) y w) (h l hl y w),
    fun l hl y w => ContMDiffAt.comp (l, y, w) (H.ψ _ (hm hl) y w) (h l hl y w)⟩

/-- **The automorphism `M_{c'}⁻¹ ∘ M_c`.** -/
def p1hnAut (c c' : p1Conf3) : HolAutS2 := p1MAutComp (p1MobAut c) (p1MobAut c').symm

lemma p1hnAut_φ (c c' : p1Conf3) (w : S2) : (p1hnAut c c').φ w = p1MobInv c' (p1Mob c w) := rfl

lemma p1hnAut_ψ (c c' : p1Conf3) (w : S2) : (p1hnAut c c').ψ w = p1MobInv c (p1Mob c' w) := rfl

/-- **The family `M_{c'(λ,y)}⁻¹ ∘ M_{c(λ,y)}`** for smooth `c`, `c'`. -/
theorem p1hnTg_of {Λ : Set Pg} {c c' : Pg → S2 → p1Conf3}
    (hc : ∀ l ∈ Λ, ∀ y, ContMDiffAt (𝓘(ℝ, Pg).prod 𝓘(ℝ, E2)) p1I3 ∞
      (fun q : Pg × S2 => c q.1 q.2) (l, y))
    (hc' : ∀ l ∈ Λ, ∀ y, ContMDiffAt (𝓘(ℝ, Pg).prod 𝓘(ℝ, E2)) p1I3 ∞
      (fun q : Pg × S2 => c' q.1 q.2) (l, y)) :
    P1hnTg Λ fun l y => p1hnAut (c l y) (c' l y) := by
  have hp : ∀ (l : Pg) (y w : S2), ContMDiffAt (𝓘(ℝ, Pg).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E2)))
      (𝓘(ℝ, Pg).prod 𝓘(ℝ, E2)) ∞ (fun q : Pg × S2 × S2 => (q.1, q.2.1)) (l, y, w) := fun l y w =>
    contMDiffAt_fst.prodMk (contMDiffAt_fst.comp (l, y, w) contMDiffAt_snd)
  have hw : ∀ (l : Pg) (y w : S2), ContMDiffAt (𝓘(ℝ, Pg).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E2)))
      𝓘(ℝ, E2) ∞ (fun q : Pg × S2 × S2 => q.2.2) (l, y, w) := fun l y w =>
    contMDiffAt_snd.comp (l, y, w) contMDiffAt_snd
  have h1 : ∀ l ∈ Λ, ∀ y w, ContMDiffAt (𝓘(ℝ, Pg).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E2))) p1I3 ∞
      (fun q : Pg × S2 × S2 => c q.1 q.2.1) (l, y, w) := fun l hl y w =>
    ContMDiffAt.comp (g := fun q : Pg × S2 => c q.1 q.2) (l, y, w) (hc l hl y) (hp l y w)
  have h2 : ∀ l ∈ Λ, ∀ y w, ContMDiffAt (𝓘(ℝ, Pg).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E2))) p1I3 ∞
      (fun q : Pg × S2 × S2 => c' q.1 q.2.1) (l, y, w) := fun l hl y w =>
    ContMDiffAt.comp (g := fun q : Pg × S2 => c' q.1 q.2) (l, y, w) (hc' l hl y) (hp l y w)
  exact ⟨fun l hl y w => p1hd_mobInv_smoothAt (h2 l hl y w)
      (p1hd_mob_smoothAt (h1 l hl y w) (hw l y w)),
    fun l hl y w => p1hd_mobInv_smoothAt (h1 l hl y w)
      (p1hd_mob_smoothAt (h2 l hl y w) (hw l y w))⟩

/-- **The change of target between two twisted centres**: `M_{c'(y)}⁻¹ ∘ M_{c(N_λ y)}` for a smooth
family of maps `N_λ` of the sphere. -/
theorem p1hnTg_mob {Λ : Set Pg} {c c' : S2 → p1Conf3} (hc : ContMDiff 𝓘(ℝ, E2) p1I3 ∞ c)
    (hc' : ContMDiff 𝓘(ℝ, E2) p1I3 ∞ c') {N : Pg → S2 → S2}
    (hN : ∀ l ∈ Λ, ∀ y, ContMDiffAt (𝓘(ℝ, Pg).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
      (fun q : Pg × S2 => N q.1 q.2) (l, y)) :
    P1hnTg Λ fun l y => p1hnAut (c (N l y)) (c' y) :=
  p1hnTg_of (c := fun l y => c (N l y)) (c' := fun _ y => c' y)
    (fun l hl y => ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (l, y) (hc _) (hN l hl y))
    fun l _ y => ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (l, y) (hc' _) contMDiffAt_snd

end Tg

/-! ## 2. The map on forms -/

section Form

variable (G : S2 → HolAutS2) (Ω : S2 → ℝ)

/-- `Γ(ξ)⁻¹ ∘ dg_y ∘ retr` at `g_y⁻¹(ex ξ)`, times `Ω`. -/
def p1hnL (ξ : Section E2 sphere3) (y : S2) : E3 →L[ℝ] E2 := p1bx7L (G y) Ω ξ y

/-- **`ν ↦ Ω · Γ(ξ')⁻¹ ∘ dg_y ∘ D^*(Γ(ξ) ∘ ν)`.** -/
def p1hnF (D : S2D) (ξ ξ' : Section E2 sphere3) (ν : Form E2 sphere3) : Form E2 sphere3 :=
  p1bvMl (p1hnL G Ω ξ') (zwPull D (p1bvMl (p1bx7K ξ) ν))

variable {G Ω}

/-- At the point `y` it is the map for the one automorphism `g_y`. -/
lemma p1hnF_eq (D : S2D) (ξ ξ' : Section E2 sphere3) (ν : Form E2 sphere3) (y : S2) :
    p1hnF G Ω D ξ ξ' ν y = p1bx7F (G y) Ω D ξ ξ' ν y := rfl

/-- It vanishes where `Ω` does. -/
lemma p1hnF_van {D : S2D} {ξ ξ' : Section E2 sphere3} {ν : Form E2 sphere3} (y : S2)
    (h : Ω y = 0) (v : E2) : p1hnF G Ω D ξ ξ' ν y v = 0 := by
  change Ω y • (_ : E2) = 0
  rw [h, zero_smul]

/-- Only the automorphisms at the points of the support of `Ω` enter. -/
lemma p1hnF_congr {G' : S2 → HolAutS2} {D : S2D} {ξ ξ' : Section E2 sphere3} {ν : Form E2 sphere3}
    (h : ∀ y, Ω y ≠ 0 → G y = G' y) : p1hnF G Ω D ξ ξ' ν = p1hnF G' Ω D ξ ξ' ν := by
  funext y
  by_cases h0 : Ω y = 0
  · exact ContinuousLinearMap.ext fun v => (p1hnF_van y h0 v).trans (p1hnF_van y h0 v).symm
  · change p1bx7F (G y) Ω D ξ ξ' ν y = p1bx7F (G' y) Ω D ξ ξ' ν y
    rw [h y h0]

open Classical in
/-- The function `Ω` restricted to one point. -/
def p1hnAt (Ω : S2 → ℝ) (y : S2) : S2 → ℝ := fun z => if z = y then Ω z else 0

lemma p1hnAt_self (y : S2) : p1hnAt Ω y y = Ω y := if_pos rfl

lemma p1hnAt_ne {y z : S2} (h : p1hnAt Ω y z ≠ 0) : z = y ∧ Ω z ≠ 0 := by
  by_cases hz : z = y
  · refine ⟨hz, ?_⟩
    rwa [p1hnAt, if_pos hz] at h
  · exact absurd (if_neg hz) h

lemma p1hn7F_at (g : HolAutS2) (D : S2D) (ξ ξ' : Section E2 sphere3) (ν : Form E2 sphere3)
    (y : S2) : p1bx7F g (p1hnAt Ω y) D ξ ξ' ν y = p1bx7F g Ω D ξ ξ' ν y := by
  refine ContinuousLinearMap.ext fun v => ?_
  change p1hnAt Ω y y • (_ : E2) = Ω y • (_ : E2)
  rw [p1hnAt_self]

/-- **It is anti-linear along the identity**, for `ν` anti-linear and `D` holomorphic. -/
theorem p1hnF_anti {D : S2D} {ξ ξ' : Section E2 sphere3}
    (hD : ∀ y : S2, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) D y).comp (jStdMap y) =
      (jStdMap (D y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) D y))
    (hS : ∀ y : S2, IsUnit (ncM_localAddition.transport jStd (ncMU y) (ξ' y)))
    (h : ∀ y, Ω y ≠ 0 →
      (G y).φ (ncM_localAddition.ex ⟨ncMU (D y), ξ (D y)⟩) = ncM_localAddition.ex ⟨ncMU y, ξ' y⟩)
    {ν : Form E2 sphere3} (hν : IsAntiOff jStd sphere3 ncMU ν) :
    IsAntiOff jStd sphere3 ncMU (p1hnF G Ω D ξ ξ' ν) := by
  intro y hy
  have h1 := p1bx7F_anti (g := G y) (Ω := p1hnAt Ω y) hD hS (fun z hz => by
    obtain ⟨rfl, h2⟩ := p1hnAt_ne hz
    exact h z h2) hν y hy
  exact (congrArg (fun T => T ∈ NodalSurface.antiLinearForms jStd sphere3 (ncMU y) y)
    (p1hn7F_at (Ω := Ω) (G y) D ξ ξ' ν y)).mp h1

end Form

/-! ## 3. The coefficient -/

section Co

variable {d : ℕ} (zi : S2) (ε : ℝ) (gl : (Fin d → ℝ) → S2 → HolAutS2) (Ω : (Fin d → ℝ) × S2 → ℝ)

/-- The point of the disc at which the coefficient is taken. -/
def p1hnY (q : P1BvArg d) : S2 := (extChartAt 𝓘(ℝ, E2) zi).symm (sphere3.place zi ε q.1)

/-- **`Ω_λ · Γ⁻¹ ∘ dg_{λ,y} ∘ retr`** at `g_{λ,y}⁻¹(e)`, read at the end in the chart at `z_i`. -/
def p1hnOut (q : P1BvArg d) : E3 →L[ℝ] E2 :=
  p1brcOut zi ε (gl q.2.1 (p1hnY zi ε q)) Ω q

variable {zi ε gl Ω} {q : P1BvArg d}

lemma p1hnOut_smooth {Λ : Set (Fin d → ℝ)} (hq : q.2.1 ∈ Λ) (hg : P1hnTg Λ gl)
    (hΩ : ∀ y, ContMDiffAt (𝓘(ℝ, Fin d → ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℝ) ∞ Ω (q.2.1, y))
    (h : p1bvXc zi ε q ∈ s2Good jStd zi) :
    ContDiffAt ℝ ∞ (p1hnOut (d := d) zi ε gl Ω) q := by
  have hpl : ContMDiffAt 𝓘(ℝ, P1BvArg d) 𝓘(ℝ, E2) ∞
      (fun q : P1BvArg d => sphere3.place zi ε q.1) q :=
    ((contDiff_place (X := sphere3) zi ε).comp contDiff_fst).contMDiff.contMDiffAt
  have hy : ContMDiffAt 𝓘(ℝ, P1BvArg d) 𝓘(ℝ, E2) ∞ (p1hnY (d := d) zi ε) q :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) q (contMDiff_s2_symm zi _) hpl
  have hl : ContMDiffAt 𝓘(ℝ, P1BvArg d) 𝓘(ℝ, Fin d → ℝ) ∞ (fun q : P1BvArg d => q.2.1) q :=
    (contDiff_fst.comp contDiff_snd).contMDiff.contMDiffAt
  have h0 : ContDiffAt ℝ ∞ (fun q : P1BvArg d => Ω (q.2.1, p1hnY zi ε q)) q :=
    contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (I' := 𝓘(ℝ, Fin d → ℝ).prod 𝓘(ℝ, E2)) q
      (hΩ _) (hl.prodMk hy))
  have h1 : ContDiffAt ℝ ∞ (fun q : P1BvArg d => p1btaGm jStd zi (p1bvXc zi ε q)) q :=
    ContDiffAt.comp q ((p1bta_contDiffOn_Gm jStd zi).contDiffAt (isOpen_s2Good.mem_nhds h))
      contDiff_p1bvXc.contDiffAt
  -- the point at which the derivative is taken
  have h2 : ContMDiffAt 𝓘(ℝ, P1BvArg d) 𝓘(ℝ, E2) ∞
      (fun q : P1BvArg d => (gl q.2.1 (p1hnY zi ε q)).ψ (p1bvE (d := d) zi ε q)) q :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, Fin d → ℝ).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E2)))
      (g := fun q : (Fin d → ℝ) × S2 × S2 => (gl q.1 q.2.1).ψ q.2.2) q (hg.ψ _ hq _ _)
      (hl.prodMk (hy.prodMk p1bvE_smooth))
  -- the family of maps with the coordinate of the point as a further parameter
  let Φ : ((Fin d → ℝ) × E2) × S2 → S2 := fun r =>
    (gl r.1.1 ((extChartAt 𝓘(ℝ, E2) zi).symm r.1.2)).φ r.2
  have hΦ : ∀ w, ContMDiffAt (𝓘(ℝ, (Fin d → ℝ) × E2).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ Φ
      ((q.2.1, sphere3.place zi ε q.1), w) := fun w => by
    have a0 : ContMDiffAt (𝓘(ℝ, (Fin d → ℝ) × E2).prod 𝓘(ℝ, E2)) 𝓘(ℝ, (Fin d → ℝ) × E2) ∞
        (fun r : ((Fin d → ℝ) × E2) × S2 => r.1) ((q.2.1, sphere3.place zi ε q.1), w) :=
      contMDiffAt_fst
    have a1 : ContMDiffAt (𝓘(ℝ, (Fin d → ℝ) × E2).prod 𝓘(ℝ, E2)) 𝓘(ℝ, Fin d → ℝ) ∞
        (fun r : ((Fin d → ℝ) × E2) × S2 => r.1.1) ((q.2.1, sphere3.place zi ε q.1), w) :=
      ContMDiffAt.comp (I' := 𝓘(ℝ, (Fin d → ℝ) × E2)) (g := fun r : (Fin d → ℝ) × E2 => r.1) _
        contDiff_fst.contMDiff.contMDiffAt a0
    have a2 : ContMDiffAt (𝓘(ℝ, (Fin d → ℝ) × E2).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
        (fun r : ((Fin d → ℝ) × E2) × S2 => (extChartAt 𝓘(ℝ, E2) zi).symm r.1.2)
          ((q.2.1, sphere3.place zi ε q.1), w) :=
      ContMDiffAt.comp (I' := 𝓘(ℝ, (Fin d → ℝ) × E2))
        (g := fun r : (Fin d → ℝ) × E2 => (extChartAt 𝓘(ℝ, E2) zi).symm r.2) _
        (ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (g := (extChartAt 𝓘(ℝ, E2) zi).symm)
          (f := fun r : (Fin d → ℝ) × E2 => r.2) _
          (contMDiff_s2_symm zi _) contDiff_snd.contMDiff.contMDiffAt) a0
    exact ContMDiffAt.comp (I' := 𝓘(ℝ, Fin d → ℝ).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E2)))
      (g := fun q : (Fin d → ℝ) × S2 × S2 => (gl q.1 q.2.1).φ q.2.2)
      (f := fun r : ((Fin d → ℝ) × E2) × S2 =>
        (r.1.1, (extChartAt 𝓘(ℝ, E2) zi).symm r.1.2, r.2)) _ (hg.φ _ hq _ _)
      (a1.prodMk (a2.prodMk contMDiffAt_snd))
  have h3 : ContDiffAt ℝ ∞ (fun q : P1BvArg d => p1bvAmb Φ ((q.2.1, sphere3.place zi ε q.1),
      ((gl q.2.1 (p1hnY zi ε q)).ψ (p1bvE (d := d) zi ε q) : E3))) q :=
    ContDiffAt.comp (g := p1bvAmb Φ) (f := fun q : P1BvArg d =>
        ((q.2.1, sphere3.place zi ε q.1), ((gl q.2.1 (p1hnY zi ε q)).ψ (p1bvE zi ε q) : E3))) q
      (p1bvAmb_smooth (hΦ _))
      ((((contDiff_fst.comp contDiff_snd).prodMk
        ((contDiff_place (X := sphere3) zi ε).comp contDiff_fst)).contDiffAt).prodMk (p1bv_coe h2))
  exact h0.smul ((contDiffAt_const (c := (1 : ℝ))).smul (h1.clm_comp h3))

variable {As : SectionAtlas (E := E2) sphere3 ncMU} (i : Fin As.nd) (p : ℝ × ℝ)
  (ξ : Section E2 sphere3) (l : Fin d → ℝ)

lemma p1hnOut_rd
    (hdom : p1bvXc (d := d) (As.center i) (As.ε i) (p, l, p1bvRd As ξ i p) ∈ s2Dom (As.center i))
    (v : E3) :
    p1hnOut (As.center i) (As.ε i) gl Ω (p, l, p1bvRd As ξ i p) v =
      tangentCoordChange 𝓘(ℝ, E2) (p1bt9y (As.center i) (As.ε i) p) (As.center i)
        (p1bt9y (As.center i) (As.ε i) p)
        (p1hnL (gl l) (fun y => Ω (l, y)) ξ (p1bt9y (As.center i) (As.ε i) p) v) :=
  p1brcOut_rd (g := gl l (p1bt9y (As.center i) (As.ε i) p)) i p ξ l hdom v

end Co

/-! ## 4. The family of fibre maps -/

section Fam

variable {As : SectionAtlas (E := E2) sphere3 ncMU} (hAs : DiscsInCharts As)
  (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs)
  {d : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {W : ScBanach}
  {Pa : Type} [NormedAddCommGroup Pa] [NormedSpace ℝ Pa] [FiniteDimensional ℝ Pa]

local notation "FS" => s2FibSc jStd hAs δs h0s hmonos
local notation "CX" => p1buCX As 1 δs h0s hmonos
local notation "CD" => p1buCX As d δs h0s hmonos
local notation "repS" => IsRep (A := As) (δ := δs) (h0 := h0s) (hmono := hmonos)

set_option maxRecDepth 4000 in
/-- The far part near a point, with the parameter of the target maps in `ℝᵈ ∖ 0`. -/
theorem p1hn_exists_farD (GS : GlueData As) {u₀ : (parDom V W) 0} {G : Set ((parDom V W) 0)}
    (hG : IsOpen G) (hu₀ : u₀ ∈ G) {m : (parDom V W) 0 → (CX) 0}
    {m' : (parDom V W) 0 → (CD) 0} {l : (parDom V W) 0 → Fin d → ℝ} {Λl : Set (Fin d → ℝ)}
    (hΛl : IsOpen Λl) (hl₀ : l u₀ ∈ Λl) (hl₀' : l u₀ ≠ 0)
    (hm : IsScSmooth (E := parDom V W) (F := CX) G m)
    (hm' : IsScSmooth (E := parDom V W) (F := CD) G m')
    {ξ ξ' : (parDom V W) 0 → Section E2 sphere3}
    (hl : ∀ u, ((m u).1 : Fin 1 → ℝ) = fun _ => 1) (hl' : ∀ u, ((m' u).1 : Fin d → ℝ) = l u)
    (hc : ∀ u ∈ G, IsContSection ncMU (ξ u) ∧ repS (ξ u) (m u).2)
    (hc' : ∀ u ∈ G, IsContSection ncMU (ξ' u) ∧ repS (ξ' u) (m' u).2)
    (hs : P1bx7Sm As (ξ u₀)) (hs' : P1bx7Sm As (ξ' u₀))
    {gl : (Fin d → ℝ) → S2 → HolAutS2} (hgl : P1hnTg Λl gl)
    {Ω : (Fin d → ℝ) × S2 → ℝ} (hΩ : ∀ b ∈ Λl, ∀ y,
      ContMDiffAt (𝓘(ℝ, Fin d → ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℝ) ∞ Ω (b, y))
    {Λ : Set Pa} (hΛ : IsOpen Λ) {Nf : Pa × S2 → S2}
    (hNf : ∀ κ ∈ Λ, ∀ y, ContMDiffAt (𝓘(ℝ, Pa).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ Nf (κ, y))
    {D : Pa → S2D} (hD : ∀ κ ∈ Λ, ∀ y, D κ y = Nf (κ, y))
    {κ : (parDom V W) 0 → Pa} (hκ : IsScSmooth (E := parDom V W) (F := ScBanach.const Pa) G κ)
    (hκ₀ : κ u₀ ∈ Λ) :
    ∃ G' : Set ((parDom V W) 0), IsOpen G' ∧ u₀ ∈ G' ∧ G' ⊆ G ∧ MapsTo κ G' Λ ∧
      ∃ R : (parDom V W) 0 → (FS) 0 →L[ℝ] (FS) 0, P1BvFib G' R ∧
        ∀ u ∈ G', ∀ (ν : Form E2 sphere3) (w : (FS) 0),
          IsAntiOff jStd sphere3 ncMU (p1hnF (gl (l u)) (fun y => Ω (l u, y)) (D (κ u)) (ξ u)
              (ξ' u) ν) →
          IsFormRep (A := As) (δ := δs) (h0 := h0s) (hmono := hmonos) ν w.1 →
          IsFormRep (A := As) (δ := δs) (h0 := h0s) (hmono := hmonos)
            (p1hnF (gl (l u)) (fun y => Ω (l u, y)) (D (κ u)) (ξ u) (ξ' u) ν) (R u w).1 := by
  have h1 : (fun _ => 1 : Fin 1 → ℝ) ≠ 0 := fun e => one_ne_zero (congrFun e 0)
  obtain ⟨g₁, e₁, he₁, H₁⟩ := p1bv_exists_coef (E' := E2) (E'' := E3) hAs (hc u₀ hu₀).1 h1
    (f := fun i => p1bx7In (As.center i) (As.ε i))
    (Ω := fun i => p1bvXc (As.center i) (As.ε i) ⁻¹' s2Good jStd (As.center i))
    (fun i => isOpen_s2Good.preimage contDiff_p1bvXc.continuous)
    (fun i q hq => (p1bx7In_smooth (s2Good_sub jStd _ hq)).contDiffWithinAt) hs
  obtain ⟨g₂, e₂, he₂, H₂⟩ := p1bv_exists_coef (E' := E3) (E'' := E2) hAs (hc' u₀ hu₀).1 hl₀'
    (f := fun i => p1hnOut (As.center i) (As.ε i) gl Ω)
    (Ω := fun i => (p1bvXc (As.center i) (As.ε i) ⁻¹' s2Good jStd (As.center i)) ∩
      (fun q : P1BvArg d => q.2.1) ⁻¹' Λl)
    (fun i => (isOpen_s2Good.preimage contDiff_p1bvXc.continuous).inter
      (hΛl.preimage (continuous_fst.comp continuous_snd)))
    (fun i q hq => (p1hnOut_smooth hq.2 hgl (hΩ _ hq.2) hq.1).contDiffWithinAt)
    (fun i p hp => ⟨hs' i p hp, hl₀⟩)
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
    {q : Pa × (CX) 0 × (CD) 0 | q.1 ∈ B ∧ ‖q.2.1.2 - (m u₀).2‖ * (s2SupK As + 1) < e₁ ∧
      (‖q.2.2.2 - (m' u₀).2‖ * (s2SupK As + 1) < e₂ ∧
        ‖(q.2.2.1 : Fin d → ℝ) - l u₀‖ < e₂)}) with hG'
  have hG'o : IsOpen G' := by
    refine ContinuousOn.isOpen_inter_preimage (hcκ.prodMk (hcm.prodMk hcm')) hG ?_
    have o₁ : IsOpen {q : Pa × (CX) 0 × (CD) 0 | q.1 ∈ B} := hB.preimage continuous_fst
    have o₂ : IsOpen {q : Pa × (CX) 0 × (CD) 0 |
        ‖q.2.1.2 - (m u₀).2‖ * (s2SupK As + 1) < e₁} :=
      isOpen_lt ((((continuous_snd.comp (continuous_fst.comp continuous_snd)).sub
        continuous_const).norm).mul continuous_const) continuous_const
    have o₃ : IsOpen {q : Pa × (CX) 0 × (CD) 0 |
        ‖q.2.2.2 - (m' u₀).2‖ * (s2SupK As + 1) < e₂} :=
      isOpen_lt ((((continuous_snd.comp (continuous_snd.comp continuous_snd)).sub
        continuous_const).norm).mul continuous_const) continuous_const
    have o₄ : IsOpen {q : Pa × (CX) 0 × (CD) 0 | ‖(q.2.2.1 : Fin d → ℝ) - l u₀‖ < e₂} :=
      isOpen_lt (((continuous_fst.comp (continuous_snd.comp continuous_snd)).sub
        continuous_const).norm) continuous_const
    exact o₁.inter (o₂.inter (o₃.inter o₄))
  have hu₀' : u₀ ∈ G' := by
    refine ⟨hu₀, hκB, ?_, ?_, ?_⟩
    · change ‖(m u₀).2 - (m u₀).2‖ * _ < e₁
      rw [sub_self, norm_zero, zero_mul]; exact he₁
    · change ‖(m' u₀).2 - (m' u₀).2‖ * _ < e₂
      rw [sub_self, norm_zero, zero_mul]; exact he₂
    · change ‖((m' u₀).1 : Fin d → ℝ) - l u₀‖ < e₂
      rw [hl' u₀, sub_self, norm_zero]; exact he₂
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
      (fun _ => 1) (fun i p hp k r => by
        obtain ⟨k1, k2⟩ := H₁ i p hp (fun _ => 1) (p1bvRd As (ξ u) i p) (hz _ he₁)
          (p1bv_near c1 (hc u₀ hu₀).1 c2 (hc u₀ hu₀).2 hu.2.2.1 i hp)
        exact (k2 k r).trans (congrArg (crd k)
          (p1bx7In_rd (ξ u) p i (s2Good_sub jStd _ k1) _))) hw
    have em : m u = ((((fun _ => 1 : Fin 1 → ℝ), (m u).2)) : (CX) 0) := Prod.ext (hl u) rfl
    have em' : m' u = (((l u, (m' u).2)) : (CD) 0) := Prod.ext (hl' u) rfl
    replace f1 := (congrArg (fun q : (CX) 0 => IsFormRep (A := p1nsCst E3 As) (δ := δs)
      (h0 := h0s) (hmono := hmonos) (p1bvMl (p1bx7K (ξ u)) ν)
      (p1buC_clm (E' := E2) g₁ hAs GS δs h0s hmonos q w.1)) em.symm).mp f1
    have f2 := rT (κ u) hu.2.1 _ _ f1
    have f3 := p1bv_coef_rep_id (hA := hAs) (G := GS) (L := p1hnL (gl (l u)) (fun y => Ω (l u, y))
        (ξ' u)) c2' (l u)
      (fun i p hp k r => by
        obtain ⟨k1, k2⟩ := H₂ i p hp (l u) (p1bvRd As (ξ' u) i p)
          (by have h5 := hu.2.2.2.2; change ‖((m' u).1 : Fin d →
              ℝ) - l u₀‖ < e₂ at h5; rwa [hl' u] at h5)
          (p1bv_near c1' (hc' u₀ hu₀).1 c2' (hc' u₀ hu₀).2 hu.2.2.2.1 i hp)
        exact (k2 k _).trans (congrArg (crd k)
          (p1hnOut_rd i p (ξ' u) (l u) (s2Good_sub jStd _ k1.1) _))) f2
    replace f3 := (congrArg (fun q : (CD) 0 => IsFormRep (A := As) (δ := δs)
      (h0 := h0s) (hmono := hmonos) (p1hnF (gl (l u)) (fun y => Ω (l u, y)) (D (κ u)) (ξ u)
          (ξ' u) ν)
      (p1buC_clm g₂ hAs GS δs h0s hmonos q (T (κ u) 0
        (p1buC_clm (E' := E2) g₁ hAs GS δs h0s hmonos (m u) w.1)))) em'.symm).mp f3
    have hmem := formsSub_le jStd As δs h0s hmonos ⟨_, hν, f3⟩
    have hp := congrArg Subtype.val (hP _ hmem)
    exact (congrArg (fun r => IsFormRep (A := As) (δ := δs) (h0 := h0s) (hmono := hmonos)
      (p1hnF (gl (l u)) (fun y => Ω (l u, y)) (D (κ u)) (ξ u) (ξ' u) ν) r) hp).mpr f3


/-! ### The parameter in a finite-dimensional space -/

variable {Pg : Type} [NormedAddCommGroup Pg] [NormedSpace ℝ Pg] [FiniteDimensional ℝ Pg]

/-- The projection `ℝ^{1+n} → Pg`, `n = dim Pg`. -/
def p1hnPr (Pg : Type) [NormedAddCommGroup Pg] [NormedSpace ℝ Pg] [FiniteDimensional ℝ Pg] :
    (Fin (Module.finrank ℝ Pg + 1) → ℝ) →L[ℝ] Pg :=
  (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := Fin (Module.finrank ℝ Pg) → ℝ) (F := Pg)
    (by simp) : (Fin (Module.finrank ℝ Pg) → ℝ) →L[ℝ] Pg).comp
      (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.succ)

/-- The section `λ ↦ (1, λ)`. -/
def p1hnIn (l : Pg) : Fin (Module.finrank ℝ Pg + 1) → ℝ :=
  Fin.cons 1 ((ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := Fin (Module.finrank ℝ Pg) → ℝ)
    (F := Pg) (by simp)).symm l)

lemma p1hnPr_In (l : Pg) : p1hnPr Pg (p1hnIn l) = l := by
  change (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := Fin (Module.finrank ℝ Pg) → ℝ)
    (F := Pg) (by simp)) (fun i => p1hnIn l i.succ) = l
  exact ContinuousLinearEquiv.apply_symm_apply _ _

lemma p1hnIn_ne (l : Pg) : p1hnIn l ≠ 0 := fun h => one_ne_zero (congrFun h 0)

lemma contDiff_p1hnIn : ContDiff ℝ ∞ (p1hnIn (Pg := Pg)) := by
  refine contDiff_pi.2 fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · exact contDiff_const
  · exact (contDiff_pi.1 (ContinuousLinearEquiv.contDiff _) j)

/-- **The far part near a point**, for automorphisms `g_{λ,y}` of the target and a function `Ω_λ`
which depend on a finite-dimensional parameter `λ(u)`. -/
theorem p1hn_exists_far (GS : GlueData As) {u₀ : (parDom V W) 0} {G : Set ((parDom V W) 0)}
    (hG : IsOpen G) (hu₀ : u₀ ∈ G) {m m' : (parDom V W) 0 → (CX) 0}
    (hm : IsScSmooth (E := parDom V W) (F := CX) G m)
    (hm' : IsScSmooth (E := parDom V W) (F := CX) G m')
    {ξ ξ' : (parDom V W) 0 → Section E2 sphere3}
    (hl : ∀ u, ((m u).1 : Fin 1 → ℝ) = fun _ => 1)
    (hc : ∀ u ∈ G, IsContSection ncMU (ξ u) ∧ repS (ξ u) (m u).2)
    (hc' : ∀ u ∈ G, IsContSection ncMU (ξ' u) ∧ repS (ξ' u) (m' u).2)
    (hs : P1bx7Sm As (ξ u₀)) (hs' : P1bx7Sm As (ξ' u₀))
    {Λg : Set Pg} (hΛg : IsOpen Λg) {gf : Pg → S2 → HolAutS2} (hg : P1hnTg Λg gf)
    {Ω : Pg × S2 → ℝ} (hΩ : ∀ b ∈ Λg, ∀ y,
      ContMDiffAt (𝓘(ℝ, Pg).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℝ) ∞ Ω (b, y))
    {l : (parDom V W) 0 → Pg} (hls : IsScSmooth (E := parDom V W) (F := ScBanach.const Pg) G l)
    (hl₀ : l u₀ ∈ Λg)
    {Λ : Set Pa} (hΛ : IsOpen Λ) {Nf : Pa × S2 → S2}
    (hNf : ∀ κ ∈ Λ, ∀ y, ContMDiffAt (𝓘(ℝ, Pa).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ Nf (κ, y))
    {D : Pa → S2D} (hD : ∀ κ ∈ Λ, ∀ y, D κ y = Nf (κ, y))
    {κ : (parDom V W) 0 → Pa} (hκ : IsScSmooth (E := parDom V W) (F := ScBanach.const Pa) G κ)
    (hκ₀ : κ u₀ ∈ Λ) :
    ∃ G' : Set ((parDom V W) 0), IsOpen G' ∧ u₀ ∈ G' ∧ G' ⊆ G ∧ MapsTo κ G' Λ ∧
      ∃ R : (parDom V W) 0 → (FS) 0 →L[ℝ] (FS) 0, P1BvFib G' R ∧
        ∀ u ∈ G', ∀ (ν : Form E2 sphere3) (w : (FS) 0),
          IsAntiOff jStd sphere3 ncMU
            (p1hnF (gf (l u)) (fun y => Ω (l u, y)) (D (κ u)) (ξ u) (ξ' u) ν) →
          IsFormRep (A := As) (δ := δs) (h0 := h0s) (hmono := hmonos) ν w.1 →
          IsFormRep (A := As) (δ := δs) (h0 := h0s) (hmono := hmonos)
            (p1hnF (gf (l u)) (fun y => Ω (l u, y)) (D (κ u)) (ξ u) (ξ' u) ν) (R u w).1 := by
  have hGd : IsScDomain (parDom V W) G := (relOpen_of_isOpen hG).isScDomain
  have hin0 : IsScSmooth (E := ScBanach.const Pg)
      (F := ScBanach.const (Fin (Module.finrank ℝ Pg + 1) → ℝ)) univ (p1hnIn (Pg := Pg)) :=
    isScSmooth_of_contDiffOn_const_finiteDim (isScDomain_univ _) contDiff_p1hnIn.contDiffOn
  have hin : IsScSmooth (E := parDom V W)
      (F := ScBanach.const (Fin (Module.finrank ℝ Pg + 1) → ℝ)) G fun u => p1hnIn (l u) :=
    IsScSmooth.comp (E := parDom V W) (F := ScBanach.const Pg)
      (G := ScBanach.const (Fin (Module.finrank ℝ Pg + 1) → ℝ)) (f := l) (g := p1hnIn (Pg := Pg))
      hGd (isScDomain_univ _) hin0 hls (mapsTo_univ _ _)
  have h2 : IsScSmooth (E := parDom V W) (F := blocks As δs h0s hmonos) G fun u => (m' u).2 :=
    IsScSmooth.comp hGd (isScDomain_univ _)
      (((ScBanach.const (Fin 1 → ℝ)).prodSndOp (blocks As δs h0s hmonos)).isScSmooth
        (isScDomain_univ _)) hm' (mapsTo_univ _ _)
  have hpr := (p1hnPr Pg).contDiff (n := ∞)
  obtain ⟨G', h1, h3, h4, h5, R, hR, H⟩ := p1hn_exists_farD (d := Module.finrank ℝ Pg + 1) hAs δs
    h0s hmonos GS hG hu₀ (m := m) (m' := fun u => (p1hnIn (l u), (m' u).2))
    (l := fun u => p1hnIn (l u)) (Λl := p1hnPr Pg ⁻¹' Λg) (hΛg.preimage (p1hnPr Pg).continuous)
    (by change p1hnPr Pg (p1hnIn (l u₀)) ∈ Λg; rw [p1hnPr_In]; exact hl₀) (p1hnIn_ne _) hm
    (hin.scPair hGd h2) hl (fun _ => rfl) hc hc' hs hs'
    (gl := fun t y => gf (p1hnPr Pg t) y)
    (hg.comp_par (fun t _ => hpr.contDiffAt) fun t ht => ht)
    (Ω := fun q => Ω (p1hnPr Pg q.1, q.2))
    (fun t ht y => ContMDiffAt.comp (I' := 𝓘(ℝ, Pg).prod 𝓘(ℝ, E2)) (t, y) (hΩ _ ht y)
      ((ContMDiffAt.comp (I' := 𝓘(ℝ, Fin (Module.finrank ℝ Pg + 1) → ℝ)) (t, y)
        hpr.contMDiff.contMDiffAt contMDiffAt_fst).prodMk contMDiffAt_snd))
    hΛ hNf hD hκ hκ₀
  refine ⟨G', h1, h3, h4, h5, R, hR, fun u hu ν w => ?_⟩
  have h := H u hu ν w
  simp only [p1hnPr_In] at h
  exact h

end Fam

end GWMemoir
