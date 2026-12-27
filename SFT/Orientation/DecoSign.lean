import SFT.Lift.BasePoints
import SFT.Hamiltonian.RigidCount
import SFT.Orientation.CentreOr

/-!
# The sign for a change of the decoration of a building

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 11.1.

Two decorations of a building differ by the orders `L`, `L'` of the punctures and by rotations of the asymptotic markers by `j_x / κ_x`.

* `Building.decoSign`: the exponent of the sign, the Koszul exponent of the change of the order plus `∑ j_x` over the bad orbits;
* `Building.RayTurn`: the markers differ by the rotations by `j_x / κ_x`;
* `Building.decoSign_map`, `Building.RayTurn.pull`: both are compatible with maps of decorations which commute with the rotations.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Topology Filter
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

/-- The Koszul exponent depends only on the parities of the letters which occur. -/
theorem koszulExp_congr {L : Type*} {π π' : L → ZMod 2} {a b : List L} (h : ∀ x ∈ a, π x = π' x) : Weyl.koszulExp π a b = Weyl.koszulExp π' a b := by
  unfold Weyl.koszulExp
  generalize (fun x => _ : L → ℕ) = ρ
  induction a with
  | nil => rfl
  | cons x a ih =>
    rw [Weyl.invs_cons, Weyl.invs_cons, ih fun y hy => h y (List.mem_cons_of_mem _ hy), Weyl.cr, Weyl.cr, h x List.mem_cons_self]
    refine congrArg (· + _) (congrArg List.sum (List.map_congr_left fun y hy => ?_))
    rw [h y (List.mem_cons_of_mem _ hy)]

namespace Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}
  {k : ℕ} {δ : OrbitsStar H → ℝ} {bp : orbits H → Q} {α β : Building H k δ}

open Classical in
/-- `1` for a bad orbit, `0` otherwise. -/
def badPar : OrbitsStar H → ZMod 2
  | none => 0
  | some P => if IsBad H P.1 then 1 else 0

/-- **The exponent of the sign for a change of the decoration**: `L` is replaced by `L'`, and the marker at `x` is rotated by `j_x / κ_x`. -/
def decoSign (par : orbits H → ZMod 2) (α : Building H k δ) (j : α.dom.S → ℕ) (L L' : List α.dom.S) : ZMod 2 :=
  (L'.map fun x => (j x : ZMod 2) * badPar (α.data.orbit x)).sum + Weyl.koszulExp (ptPar par α) L L'

variable {par : orbits H → ZMod 2}

theorem decoSign_map {f : α.dom.S → β.dom.S} {j : β.dom.S → ℕ} {L L' : List α.dom.S} (hf : ∀ x ∈ L, β.data.orbit (f x) = α.data.orbit x) (hp : L.Perm L') (hn : (L.map f).Nodup) :
    decoSign par β j (L.map f) (L'.map f) = decoSign par α (fun x => j (f x)) L L' := by
  rw [decoSign, decoSign, Weyl.koszulExp_map _ f hp hn, List.map_map]
  have h1 : L'.map ((fun x => (j x : ZMod 2) * badPar (β.data.orbit x)) ∘ f) = L'.map fun x => (j (f x) : ZMod 2) * badPar (α.data.orbit x) :=
    List.map_congr_left fun x hx => by change (j (f x) : ZMod 2) * badPar (β.data.orbit (f x)) = _; rw [hf x (hp.mem_iff.2 hx)]
  have h2 : Weyl.koszulExp (fun x => ptPar par β (f x)) L L' = Weyl.koszulExp (ptPar par α) L L' := koszulExp_congr fun x hx => congrArg (opar par) (hf x hx)
  rw [h1, h2]

/-- Only the order changes. -/
theorem decoSign_zero (L L' : List α.dom.S) : decoSign par α (fun _ => 0) L L' = Weyl.koszulExp (ptPar par α) L L' := by
  rw [decoSign, List.sum_eq_zero, zero_add]
  intro z hz
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hz
  rw [Nat.cast_zero, zero_mul]

open Classical in
/-- Only the marker at one puncture is rotated, by `1 / κ`. -/
theorem decoSign_single {L : List α.dom.S} (hn : L.Nodup) {z : α.dom.S} (hz : z ∈ L) : decoSign par α (fun x => if x = z then 1 else 0) L L = badPar (α.data.orbit z) := by
  rw [decoSign, Weyl.koszulExp_self _ hn, add_zero]
  have h1 : (fun x => (((if x = z then 1 else 0 : ℕ)) : ZMod 2) * badPar (α.data.orbit x)) = fun x => if x = z then badPar (α.data.orbit z) else 0 := by
    funext x
    by_cases h : x = z
    · subst h; simp
    · simp [h]
  rw [h1]
  clear h1
  generalize badPar (α.data.orbit z) = c
  induction L with
  | nil => exact (List.not_mem_nil hz).elim
  | cons y L ih =>
    obtain ⟨h2, h3⟩ := List.nodup_cons.1 hn
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 hz with rfl | h4
    · rw [if_pos rfl, List.sum_eq_zero, add_zero]
      intro w hw
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hw
      exact if_neg fun h => h2 (Eq.subst (motive := fun w => w ∈ L) h hx)
    · rw [if_neg fun h => h2 (Eq.subst (motive := fun w => w ∈ L) h.symm h4), zero_add, ih h3 h4]

/-- **The rays `ray'` are the rays `ray`, rotated by `j_x / κ_x`**, up to positive factors. -/
def RayTurn (α : Building H k δ) (j : α.dom.S → ℕ) (ray ray' : α.dom.S → E2) : Prop :=
  ∀ x, α.IsFree x → ∀ P, α.data.orbit x = some P → ∃ r : ℝ, 0 < r ∧ ray' x = r • α.dom.rot x (j x / P.1.k) (ray x)

theorem rot_smul (α : Building H k δ) (x : α.dom.S) (θ r : ℝ) (v : E2) : α.dom.rot x θ (r • v) = r • α.dom.rot x θ v := (α.dom.rotL x θ).map_smul r v

theorem rot_zero (α : Building H k δ) (x : α.dom.S) (v : E2) : α.dom.rot x 0 v = v := by simp [NodedSurface.rot]

theorem rayTurn_zero (α : Building H k δ) (ray : α.dom.S → E2) : RayTurn α (fun _ => 0) ray ray := fun x _ P _ => ⟨1, one_pos, by rw [Nat.cast_zero, zero_div, rot_zero, one_smul]⟩

/-- The map of decorations commutes with the rotations of the rays. -/
def DecoMap.IsRot (F : DecoMap bp α β) : Prop := ∀ x, α.IsFree x → ∀ θ v, F.L x (α.dom.rot x θ v) = β.dom.rot (F.f x) θ (F.L x v)

/-- **The rotations of the markers are preserved.** -/
theorem RayTurn.pull {F : DecoMap bp α β} (hF : F.IsRot) {j : β.dom.S → ℕ} {e e' : NumDeco bp α} {f f' : NumDeco bp β} (h : F.Rel e f) (h' : F.Rel e' f') (t : RayTurn β j f.ray f'.ray) : RayTurn α (fun x => j (F.f x)) e.ray e'.ray := by
  intro x hx P hP
  obtain ⟨r, hr, e1⟩ := h.2.2.2 x hx
  obtain ⟨r', hr', e2⟩ := h'.2.2.2 x hx
  obtain ⟨s, hs, e3⟩ := t (F.f x) (F.isFree hx) P ((F.orbit x hx).trans hP)
  refine ⟨r'⁻¹ * (s * r), mul_pos (inv_pos.2 hr') (mul_pos hs hr), (F.bij x hx).1 ?_⟩
  rw [map_smul, hF x hx, mul_smul, mul_smul, eq_inv_smul_iff₀ hr'.ne', ← e2, e3, e1, rot_smul]

theorem isRot_ofIso [T2Space Q] (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) (hδ' : ∀ o, δ o < 2 * Real.pi) (f : Iso α β) : (DecoMap.ofIso (bp := bp) hk hδ hδ' f).IsRot := fun x _ θ v => f.φ.D_rot x θ v

/-- **The exponent of the sign is preserved** by a map of decorations. -/
theorem DecoMap.Rel.decoSign {F : DecoMap bp α β} {e e' : NumDeco bp α} {f f' : NumDeco bp β} (h : F.Rel e f) (h' : F.Rel e' f') (j : β.dom.S → ℕ) :
    SFT.Building.decoSign par β j f.toDeco.ends f'.toDeco.ends = SFT.Building.decoSign par α (fun x => j (F.f x)) e.toDeco.ends e'.toDeco.ends := by
  have hm : ∀ (d : NumDeco bp α) x, x ∈ d.toDeco.ends ↔ α.IsFree x := fun d x => by
    rw [Deco.ends, List.mem_append]; exact or_congr (d.memP x) (d.memN x)
  have hn : ∀ d : NumDeco bp α, d.toDeco.ends.Nodup := fun d => List.nodup_append.2 ⟨d.nodupP, d.nodupN, fun x h1 y h2 e => by
    subst e; exact disjoint_left.1 α.isBuilding.neg_pos ((d.memN x).1 h2) ((d.memP x).1 h1)⟩
  have e1 : f.toDeco.ends = e.toDeco.ends.map F.f := by rw [Deco.ends, Deco.ends, List.map_append, h.1, h.2.1]
  have e2 : f'.toDeco.ends = e'.toDeco.ends.map F.f := by rw [Deco.ends, Deco.ends, List.map_append, h'.1, h'.2.1]
  rw [e1, e2]
  exact decoSign_map (fun x hx => F.orbit x ((hm _ x).1 hx)) ((List.perm_ext_iff_of_nodup (hn _) (hn _)).2 fun x => (hm _ x).trans (hm _ x).symm)
    (nodup_map_injOn F.injFree (fun x hx => (hm _ x).1 hx) (hn _))

end Building

/-- The transport in a chart commutes with the rotations. -/
theorem ChartData.isRot_decoMap {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ}
    {δ : WeightSequence J} [CompactSpace Q] {bp : orbits H → Q} {X : ChartData δ} {p : X.Sp 0} (hp : p ∈ X.O) : (decoMap bp hp).IsRot := by
  intro x hx θ v
  have h1 : ∀ θ' : ℝ, (NodedSurface.sigma X.Y).rot x θ ((NodedSurface.sigma X.Y).rot x θ' v) = (NodedSurface.sigma X.Y).rot x θ' ((NodedSurface.sigma X.Y).rot x θ v) := fun θ' => by
    simp only [NodedSurface.rot, map_add, map_smul, smul_add, smul_smul]
    rw [mul_comm (Real.cos (2 * Real.pi * θ)), mul_comm (Real.sin (2 * Real.pi * θ)), mul_comm (Real.cos (2 * Real.pi * θ)), mul_comm (Real.sin (2 * Real.pi * θ))]
    abel
  change prD p x ((NodedSurface.sigma X.Y).rot x (X.turn p x) ((NodedSurface.sigma X.Y).rot x θ v)) = _
  rw [← h1]
  exact X.prD_rot p hp (isFree_iff.1 hx) θ _

end SFT
