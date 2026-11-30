import GWMemoir.Lem314Disks

/-!
# The small disk structure `D''` with unequal shifts at the two nodal points

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1 (small disk
structures, p. 13) and §3.2 (Theorem 3.13 and Lemma 3.14, pp. 70–71).

For a small disk structure `D` (`nodeU_Disks`) and `h_x, h_y ≥ 0`, the discs
`D''_x = σ_x([h_x, ∞) × S¹) ∪ {x}`, `D''_y = σ_y((-∞, -h_y] × S¹) ∪ {y}`, with the polar
coordinates `σ''_x(s, t) = σ_x(s + h_x, t)`, `σ''_y(s', t') = σ_y(s' - h_y, t')`, form another
small disk structure (`nodeU_Disks.shrinkXY`).  This is the disk structure `D''` of
`GWMemoir.SaDiskLowHTwo` and `GWMemoir.SaDiskLowHQTwo`: its node pairs are read at `s'' > 0`,
that is at `s > h_x` near `x` and at `s' < -h_y` near `y`.

* `nodeU_Disks.shrinkXY D h_x h_y`, for all `h_x, h_y ≥ 0`; for `h_x = h_y = h` it is
  `D.shrink h` (`shrinkXY_self`).
* Its disc at `x` is that of `D.shrink h_x`, its disc at `y` that of `D.shrink h_y`
  (`shrinkXY_Dx`, `shrinkXY_Dy`), so the discs lie in those of `D`, the core of `D` lies in its
  core (`sdlD_core_mono`), and the collar points of `D` with `s < h_x`, `s' > -h_y` lie in its
  core (`sdlD_σx_core`, `sdlD_σy_core`).
* `sdlD_sec_mono`: a section for `D` is a section for `D''`.
* **`sdlD_ne_shrink`**: for `h_x ≠ h_y`, `D''` is not `D.shrink h` for `h = (h_x + h_y)/2`:
  the discs at `x` differ.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

open Neck

namespace nodeU_Disks

variable (D : nodeU_Disks) {hx hy : ℝ} (hx0 : 0 ≤ hx) (hy0 : 0 ≤ hy)

/-- **The small disk structure `D''`**: `σ''_x(s, t) = σ_x(s + h_x, t)`,
`σ''_y(s', t') = σ_y(s' - h_y, t')`. -/
def shrinkXY : nodeU_Disks where
  σx := D.σx ∘ lem314_shP hx0
  σy := D.σy ∘ lem314_shN hy0
  injx := D.injx.comp (lem314_shP_injective hx0)
  injy := D.injy.comp (lem314_shN_injective hy0)
  disj _ _ := D.disj _ _
  x_notx _ := D.x_notx _
  y_notx _ := D.y_notx _
  x_noty _ := D.x_noty _
  y_noty _ := D.y_noty _
  contx := D.contx.comp (lem314_continuous_shP hx0)
  conty := D.conty.comp (lem314_continuous_shN hy0)
  limx := (D.shrink hx0).limx
  limy := (D.shrink hy0).limy
  marked i := ⟨((D.shrink hx0).marked i).1, ((D.shrink hy0).marked i).2⟩

lemma shrinkXY_σx (p : HalfP) : (D.shrinkXY hx0 hy0).σx p = D.σx (lem314_shP hx0 p) := rfl

lemma shrinkXY_σy (p : HalfN) : (D.shrinkXY hx0 hy0).σy p = D.σy (lem314_shN hy0 p) := rfl

/-- For equal shifts, `D''` is the disk structure `D.shrink h` of `GWMemoir.Lem314Disks`. -/
theorem shrinkXY_self {h : ℝ} (hh : 0 ≤ h) : D.shrinkXY hh hh = D.shrink hh := rfl

lemma shrinkXY_Dx : (D.shrinkXY hx0 hy0).Dx = (D.shrink hx0).Dx := rfl

lemma shrinkXY_Dy : (D.shrinkXY hx0 hy0).Dy = (D.shrink hy0).Dy := rfl

end nodeU_Disks

variable (D : nodeU_Disks) {hx hy : ℝ} (hx0 : 0 ≤ hx) (hy0 : 0 ≤ hy)

lemma sdlD_Dx_sub : (D.shrinkXY hx0 hy0).Dx ⊆ D.Dx := lem314_Dx_sub hx0 D

lemma sdlD_Dy_sub : (D.shrinkXY hx0 hy0).Dy ⊆ D.Dy := lem314_Dy_sub hy0 D

/-- The core of `D` lies in the core of `D''`. -/
lemma sdlD_core_mono {z : twoSpheres.S} (hz : z ∉ D.Dx ∧ z ∉ D.Dy) :
    z ∉ (D.shrinkXY hx0 hy0).Dx ∧ z ∉ (D.shrinkXY hx0 hy0).Dy :=
  ⟨fun h' => hz.1 (sdlD_Dx_sub D hx0 hy0 h'), fun h' => hz.2 (sdlD_Dy_sub D hx0 hy0 h')⟩

/-- A point `σ_x(s, t)` with `s < h_x` lies in the core of `D''`. -/
lemma sdlD_σx_core {p : HalfP} (hp : p.1.1 < hx) :
    D.σx p ∉ (D.shrinkXY hx0 hy0).Dx ∧ D.σx p ∉ (D.shrinkXY hx0 hy0).Dy :=
  ⟨lem314_σx_not_mem hx0 D hp, by
    rintro (h1 | ⟨p', hp'⟩)
    · exact D.y_notx p h1
    · exact D.disj p _ hp'.symm⟩

/-- A point `σ_y(s', t')` with `s' > -h_y` lies in the core of `D''`. -/
lemma sdlD_σy_core {p : HalfN} (hp : -hy < p.1.1) :
    D.σy p ∉ (D.shrinkXY hx0 hy0).Dx ∧ D.σy p ∉ (D.shrinkXY hx0 hy0).Dy :=
  ⟨by
    rintro (h1 | ⟨p', hp'⟩)
    · exact D.x_noty p h1
    · exact D.disj _ p hp', lem314_σy_not_mem hy0 D hp⟩

/-- **Sections for `D` are sections for `D''`.** -/
theorem sdlD_sec_mono {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {η : twoSpheres.S → V} (hη : η ∈ nodeU_Sec D) : η ∈ nodeU_Sec (D.shrinkXY hx0 hy0) :=
  ⟨(lem314_sec_mono hx0 D hη).1, (lem314_sec_mono hy0 D hη).2.1,
    (lem314_sec_mono hx0 D hη).2.2.1, (lem314_sec_mono hy0 D hη).2.2.2.1, hη.2.2.2.2⟩

/-- The disc at `x` of `D.shrink h` differs from that of `D.shrink h'` for `h < h'`. -/
lemma sdlD_Dx_ne {h h' : ℝ} (hh : 0 ≤ h) (hh' : 0 ≤ h') (hlt : h < h') :
    (D.shrink hh).Dx ≠ (D.shrink hh').Dx := by
  intro e
  have hm : D.σx (⟨h, mem_Ici.2 hh⟩, 0) ∈ (D.shrink hh).Dx :=
    Or.inr ⟨(⟨0, mem_Ici.2 le_rfl⟩, 0), by
      rw [nodeU_Disks.shrink_σx]
      congr 1
      exact Prod.ext (Subtype.ext (zero_add h)) rfl⟩
  rw [e] at hm
  exact lem314_σx_not_mem hh' D (p := (⟨h, mem_Ici.2 hh⟩, 0)) hlt hm

/-- **For unequal shifts `D''` is not an equal shrinking of `D`**: for `h_x ≠ h_y` and
`h = (h_x + h_y)/2`, the discs at `x` of `D''` and of `D.shrink h` differ. -/
theorem sdlD_ne_shrink (hne : hx ≠ hy) (hh : 0 ≤ (hx + hy) / 2) :
    (D.shrinkXY hx0 hy0).Dx ≠ (D.shrink hh).Dx := by
  rw [nodeU_Disks.shrinkXY_Dx]
  rcases lt_or_gt_of_ne hne with h | h
  · exact sdlD_Dx_ne D hx0 hh (by linarith)
  · exact (sdlD_Dx_ne D hh hx0 (by linarith)).symm

/-- `D''` differs from `D` when `h_x > 0`. -/
theorem sdlD_ne (hx1 : 0 < hx) : (D.shrinkXY hx0 hy0).Dx ≠ D.Dx :=
  lem314_shrink_ne D hx1

end GWMemoir
