import GWMemoir.NodeUnif

/-!
# A second small disk structure at the node of `twoSpheres`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1 (small disk
structures, p. 13) and §3.2 (two good uniformizing families, Theorem 3.13, p. 70).

Two good uniformizing families centred at the nodal constant map may use different small disk
structures at the nodal pair.  For a small disk structure `D` (`nodeU_Disks`) and `h ≥ 0`, the
discs `D'_x = σ_x([h, ∞) × S¹) ∪ {x}`, `D'_y = σ_y((-∞, -h] × S¹) ∪ {y}`, with the polar
coordinates `σ'_x(s, t) = σ_x(s + h, t)`, `σ'_y(s', t') = σ_y(s' - h, t')`, form another one
(`nodeU_Disks.shrink`).  In the holomorphic coordinates of `D` these are the discs of radius
`e^{-2πh}` times the radius of `D_x`, `D_y`.

## Main results

* `nodeU_Disks.shrink D h`: the small disk structure, for every `h ≥ 0`.
* `lem314_Dx_sub`, `lem314_Dy_sub`: its discs lie in those of `D`, so the core of `D` lies in the
  core of `D.shrink h` (`lem314_core_mono`).
* `lem314_sec_mono`: a section for `D` is a section for `D.shrink h`.
* **`lem314_shrink_ne`**: for `h > 0` the disc `D'_x` is not `D_x`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The shifts of the half-cylinders -/

/-- `(s, t) ↦ (s + h, t)` on `ℝ⁺ × S¹`. -/
def lem314_shP {h : ℝ} (hh : 0 ≤ h) (p : HalfP) : HalfP :=
  (⟨p.1.1 + h, mem_Ici.2 (add_nonneg p.1.2 hh)⟩, p.2)

/-- `(s', t') ↦ (s' - h, t')` on `ℝ⁻ × S¹`. -/
def lem314_shN {h : ℝ} (hh : 0 ≤ h) (p : HalfN) : HalfN :=
  (⟨p.1.1 - h, mem_Iic.2 (by linarith [mem_Iic.1 p.1.2])⟩, p.2)

variable {h : ℝ} (hh : 0 ≤ h)

lemma lem314_shP_injective : Injective (lem314_shP hh) := fun p p' e => by
  have e1 : p.1.1 + h = p'.1.1 + h := congrArg (fun r : HalfP => r.1.1) e
  have e2 : (lem314_shP hh p).2 = (lem314_shP hh p').2 := congrArg (fun r : HalfP => r.2) e
  exact Prod.ext (Subtype.ext (by linarith)) e2

lemma lem314_shN_injective : Injective (lem314_shN hh) := fun p p' e => by
  have e1 : p.1.1 - h = p'.1.1 - h := congrArg (fun r : HalfN => r.1.1) e
  have e2 : (lem314_shN hh p).2 = (lem314_shN hh p').2 := congrArg (fun r : HalfN => r.2) e
  exact Prod.ext (Subtype.ext (by linarith)) e2

lemma lem314_continuous_shP : Continuous (lem314_shP hh) :=
  (((continuous_subtype_val.comp continuous_fst).add continuous_const).subtype_mk _).prodMk
    continuous_snd

lemma lem314_continuous_shN : Continuous (lem314_shN hh) :=
  (((continuous_subtype_val.comp continuous_fst).sub continuous_const).subtype_mk _).prodMk
    continuous_snd

/-! ## 2. The small disk structure -/

namespace nodeU_Disks

variable (D : nodeU_Disks)

/-- **The smaller small disk structure** `σ'_x(s, t) = σ_x(s + h, t)`,
`σ'_y(s', t') = σ_y(s' - h, t')`. -/
def shrink : nodeU_Disks where
  σx := D.σx ∘ lem314_shP hh
  σy := D.σy ∘ lem314_shN hh
  injx := D.injx.comp (lem314_shP_injective hh)
  injy := D.injy.comp (lem314_shN_injective hh)
  disj _ _ := D.disj _ _
  x_notx _ := D.x_notx _
  y_notx _ := D.y_notx _
  x_noty _ := D.x_noty _
  y_noty _ := D.y_noty _
  contx := D.contx.comp (lem314_continuous_shP hh)
  conty := D.conty.comp (lem314_continuous_shN hh)
  limx U hU := by
    obtain ⟨S, hS⟩ := D.limx U hU
    exact ⟨S, fun p hp => hS _ (by change S ≤ p.1.1 + h; linarith)⟩
  limy U hU := by
    obtain ⟨S, hS⟩ := D.limy U hU
    exact ⟨S, fun p hp => hS _ (by change p.1.1 - h ≤ S; linarith)⟩
  marked i := by
    obtain ⟨h1, h2⟩ := D.marked i
    refine ⟨fun hm => h1 ?_, fun hm => h2 ?_⟩
    · rcases hm with hm | ⟨p, hp⟩
      · exact Or.inl hm
      · exact Or.inr ⟨_, hp⟩
    · rcases hm with hm | ⟨p, hp⟩
      · exact Or.inl hm
      · exact Or.inr ⟨_, hp⟩

lemma shrink_σx (p : HalfP) : (D.shrink hh).σx p = D.σx (lem314_shP hh p) := rfl

lemma shrink_σy (p : HalfN) : (D.shrink hh).σy p = D.σy (lem314_shN hh p) := rfl

end nodeU_Disks

variable (D : nodeU_Disks)

lemma lem314_Dx_sub : (D.shrink hh).Dx ⊆ D.Dx := by
  rintro z (hz | ⟨p, rfl⟩)
  · exact Or.inl hz
  · exact Or.inr ⟨_, rfl⟩

lemma lem314_Dy_sub : (D.shrink hh).Dy ⊆ D.Dy := by
  rintro z (hz | ⟨p, rfl⟩)
  · exact Or.inl hz
  · exact Or.inr ⟨_, rfl⟩

/-- The core of `D` lies in the core of `D.shrink h`. -/
lemma lem314_core_mono {z : twoSpheres.S} (hz : z ∉ D.Dx ∧ z ∉ D.Dy) :
    z ∉ (D.shrink hh).Dx ∧ z ∉ (D.shrink hh).Dy :=
  ⟨fun h' => hz.1 (lem314_Dx_sub hh D h'), fun h' => hz.2 (lem314_Dy_sub hh D h')⟩

/-- A point `σ_x(s, t)` with `s < h` is not in `D'_x`. -/
lemma lem314_σx_not_mem {p : HalfP} (hp : p.1.1 < h) : D.σx p ∉ (D.shrink hh).Dx := by
  rintro (h1 | ⟨p', hp'⟩)
  · exact D.x_notx p h1
  · have := D.injx hp'
    have e : p'.1.1 + h = p.1.1 := congrArg (fun r : HalfP => r.1.1) this
    linarith [mem_Ici.1 p'.1.2]

/-- A point `σ_y(s', t')` with `s' > -h` is not in `D'_y`. -/
lemma lem314_σy_not_mem {p : HalfN} (hp : -h < p.1.1) : D.σy p ∉ (D.shrink hh).Dy := by
  rintro (h1 | ⟨p', hp'⟩)
  · exact D.y_noty p h1
  · have := D.injy hp'
    have e : p'.1.1 - h = p.1.1 := congrArg (fun r : HalfN => r.1.1) this
    linarith [mem_Iic.1 p'.1.2]

/-- A point `σ_x(s, t)` with `s < h` lies in the core of `D.shrink h`. -/
lemma lem314_σx_core {p : HalfP} (hp : p.1.1 < h) :
    D.σx p ∉ (D.shrink hh).Dx ∧ D.σx p ∉ (D.shrink hh).Dy :=
  ⟨lem314_σx_not_mem hh D hp, by
    rintro (h1 | ⟨p', hp'⟩)
    · exact D.y_notx p h1
    · exact D.disj p _ hp'.symm⟩

/-- A point `σ_y(s', t')` with `s' > -h` lies in the core of `D.shrink h`. -/
lemma lem314_σy_core {p : HalfN} (hp : -h < p.1.1) :
    D.σy p ∉ (D.shrink hh).Dx ∧ D.σy p ∉ (D.shrink hh).Dy :=
  ⟨by
    rintro (h1 | ⟨p', hp'⟩)
    · exact D.x_noty p h1
    · exact D.disj _ p hp', lem314_σy_not_mem hh D hp⟩

/-- **The two disk structures differ** for `h > 0`: `σ_x(0, 0) ∈ D_x \ D'_x`. -/
theorem lem314_shrink_ne (hh0 : 0 < h) : (D.shrink hh0.le).Dx ≠ D.Dx := by
  intro e
  have hm : D.σx (⟨0, mem_Ici.2 le_rfl⟩, 0) ∈ D.Dx := Or.inr ⟨_, rfl⟩
  rw [← e] at hm
  exact lem314_σx_not_mem hh0.le D (p := (⟨0, mem_Ici.2 le_rfl⟩, 0)) hh0 hm

/-- **Sections for `D` are sections for `D.shrink h`.** -/
theorem lem314_sec_mono {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {η : twoSpheres.S → V} (hη : η ∈ nodeU_Sec D) : η ∈ nodeU_Sec (D.shrink hh) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hη
  refine ⟨h1.comp (lem314_continuous_shP hh), h2.comp (lem314_continuous_shN hh), ?_, ?_, h5⟩
  · intro ε hε
    obtain ⟨S, hS⟩ := h3 ε hε
    refine ⟨max S 0, fun x hx => ?_⟩
    have hx0 : 0 ≤ x.1 := le_trans (le_max_right _ _) hx
    have := hS (x.1 + h, x.2) (by change S ≤ x.1 + h; linarith [le_max_left S 0])
    have e1 : extP (η ∘ (D.shrink hh).σx) x = extP (η ∘ D.σx) (x.1 + h, x.2) := by
      simp only [extP, Function.comp, nodeU_Disks.shrink_σx, lem314_shP, max_eq_left hx0,
        max_eq_left (add_nonneg hx0 hh)]
    rw [e1]
    exact this
  · intro ε hε
    obtain ⟨S, hS⟩ := h4 ε hε
    refine ⟨min S 0, fun x hx => ?_⟩
    have hx0 : x.1 ≤ 0 := le_trans hx (min_le_right _ _)
    have := hS (x.1 - h, x.2) (by change x.1 - h ≤ S; linarith [min_le_left S 0])
    have e1 : extN (η ∘ (D.shrink hh).σy) x = extN (η ∘ D.σy) (x.1 - h, x.2) := by
      simp only [extN, Function.comp, nodeU_Disks.shrink_σy, lem314_shN, min_eq_left hx0,
        min_eq_left (show x.1 - h ≤ 0 by linarith)]
    rw [e1]
    exact this

end GWMemoir
