import GWMemoir.Torus4ZO7

/-!
# The extension condition on `Z_{0,4}(T^{2n})` reduced to the nodal points `a = 0`

On the model `X_Ψ` of `Z = Z_{0,4}(T^{2n})` for the family `t4zFam L c₀ qs` with the chart maps
`H0`, every point of the smooth chart is trivially isomorphic to a point of the smooth chart, and
every point `p` of a nodal chart with gluing parameter `a ≠ 0` is isomorphic to the point
`μ_s(τ(p))` of the smooth chart (`t4g_node_eq_smooth_rel`, `t4p_smRel_all`, `t4g_sm_rel_iso`).
So the points which are not isomorphic to a point of the smooth chart are the nodal points with
`a = 0` (`t4zo_bad`), and `OrExt.ExtCond` (`T4zoExt`) follows from the local condition
`T4zoNodeExt` there, whose dense sets consist of points with `a ≠ 0` (`t4zoExt_of_nodeExt`).

* `t4zo_good_of_ne`, `t4zo_good_none`, `t4zo_bad`.
* `T4zoA`, **`T4zoNodeExt`**, **`t4zoExt_of_nodeExt`**.
  With `t4zoExt_of_nodeExt`, `memoir_theorem_1_12_torus4_zo` holds with the input `T4zoNodeExt`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace Filter
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass
open Polyfold.SBLocalization
open GroupoidalCategory.BasicConstruction GCT.VectorBundle.StrongPolyfoldBundleConstruction

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E]
variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {q' : TorusQ L} (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (Gs : GlueData As)
  (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs) {N : ℕ} (c₀ : T4gNode L)
  (qs : Fin N → TorusQ L)
  (H0 : ∀ j, T4gNodeSmSc L hsq As δs h0s hmonos (t4zFam L c₀ qs) j)
  (hT : T4zBTrans L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs) (t4fHL hskew H0)
    (t4fH322s hskew H0))
  (k' : ℕ) (δ' : ℝ) (hδs : 0 < δs 0)

local notation "SEPZ" => t4zoSEP L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs) (t4fHL hskew H0)
  (t4fH322s hskew H0) hT
local notation "SZ" => t4zoS L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs) (t4fHL hskew H0)
  (t4fH322s hskew H0) hT
local notation "PN" => t4gPN L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs)
local notation "PS" => t4gPS L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs)

/-- **A nodal point with `a ≠ 0` is isomorphic to a point of the smooth chart.** -/
theorem t4zo_good_of_ne (s : Fin 3) (j : Fin N) (p : (PN s j).O) (ha : p.down.1.1 ≠ 0) :
    OrExt.Good (SEPZ).X (SZ) ⟨ULift.up (some (s, j)), p⟩ := by
  obtain ⟨ξ, g, hξ, -⟩ := H0 j
  obtain ⟨μ, ν, -, hrel⟩ := (t4p_smRel_all s : T4gSmRel L As δs h0s hmonos s)
  obtain ⟨x', hx', hy⟩ := hrel ⟨t4gLam p.down.1.1, t4gLam_mem ha (saQCore_half p.down)⟩
    (ξ p.down)
  have hiso : Nonempty (StableMap.Iso ((PS).obj (t4gMsΛ s
      ⟨t4gLam p.down.1.1, t4gLam_mem ha (saQCore_half p.down)⟩,
        ULift.up (QuotientAddGroup.mk x'))).1 ((PN s j).obj p).1) := by
    rw [t4g_node_eq_smooth_rel s p ha (ξ p.down) (hξ p.down ha)]
    obtain ⟨f⟩ := t4g_sm_rel_iso L hsq hskew s _ (ξ p.down) x' (nodeWeights 0) hy
    exact ⟨f.symm⟩
  obtain ⟨h, -, ht⟩ := (t4g_trans_exists_iff _ p).2 hiso
  refine ⟨⟨(ULift.up none, ULift.up (some (s, j))), h⟩, rfl, ?_⟩
  change (⟨ULift.up (some (s, j)), h.tgt⟩ : (SEPZ).Obj) = _
  rw [ht]

/-- A point of the smooth chart is isomorphic to a point of the smooth chart (by the unit). -/
theorem t4zo_good_of_mem {x : (SEPZ).Obj} (hx : x ∈ SZ) : OrExt.Good (SEPZ).X (SZ) x :=
  ⟨(SEPZ).X.unit x, by rw [(SEPZ).X.src_unit]; exact hx, (SEPZ).X.tgt_unit x⟩

/-- **The points which are not isomorphic to a point of the smooth chart are the nodal points with
`a = 0`.** -/
theorem t4zo_bad {x : (SEPZ).Obj} (hx : ¬ OrExt.Good (SEPZ).X (SZ) x) :
    ∃ (s : Fin 3) (j : Fin N) (p : (PN s j).O), x = ⟨ULift.up (some (s, j)), p⟩ ∧
      p.down.1.1 = 0 := by
  obtain ⟨⟨i⟩, p⟩ := x
  cases i with
  | none => exact absurd (t4zo_good_of_mem L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT rfl) hx
  | some sj =>
    obtain ⟨s, j⟩ := sj
    refine ⟨s, j, p, rfl, ?_⟩
    by_contra ha
    exact hx (t4zo_good_of_ne L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT s j p ha)

/-- A point of `X_Ψ` is in the smooth chart or is a nodal point with `a ≠ 0`. -/
def T4zoA (x : (SEPZ).Obj) : Prop :=
  ∀ (s : Fin 3) (j : Fin N) (p : (PN s j).O), x = ⟨ULift.up (some (s, j)), p⟩ → p.down.1.1 ≠ 0

theorem t4zo_good_of_A {x : (SEPZ).Obj} (hx : T4zoA L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT x) :
    OrExt.Good (SEPZ).X (SZ) x := by
  by_contra hb
  obtain ⟨s, j, p, rfl, ha⟩ := t4zo_bad L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT hb
  exact hx s j p rfl ha

/-- **The local condition at the nodal points `a = 0`**: at every smooth nodal point `x₀` of
`X_Ψ` with gluing parameter `a = 0`, arbitrarily small open neighbourhoods `V` contain a
preconnected set `D ⊆ X_∞` of smooth points of the smooth chart or with `a ≠ 0`, whose closure
contains every smooth point of `V`. -/
def T4zoNodeExt : Prop :=
  ∀ (s : Fin 3) (j : Fin N) (p : (PN s j).O), p.down.1.1 = 0 →
    (⟨ULift.up (some (s, j)), p⟩ : (SEPZ).Obj) ∈ (SEPZ).X.PObj.smoothSet →
    ∀ U : Set (SEPZ).Obj, IsOpen U → (⟨ULift.up (some (s, j)), p⟩ : (SEPZ).Obj) ∈ U →
    ∃ V : Set (SEPZ).Obj, IsOpen V ∧ (⟨ULift.up (some (s, j)), p⟩ : (SEPZ).Obj) ∈ V ∧ V ⊆ U ∧
      ∃ D : Set (SEPZ).X.PObj.SmoothLevel, IsPreconnected D ∧
        (∀ y ∈ D, (SEPZ).X.PObj.smoothVal y ∈ V ∧
          T4zoA L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT ((SEPZ).X.PObj.smoothVal y)) ∧
        ∀ y : (SEPZ).X.PObj.SmoothLevel, (SEPZ).X.PObj.smoothVal y ∈ V → y ∈ closure D

/-- **`T4zoExt` from the local condition at the nodal points `a = 0`.** -/
theorem t4zoExt_of_nodeExt (h : T4zoNodeExt L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT) :
    T4zoExt L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT := by
  intro x₀ hs hbad U hU hx₀
  obtain ⟨s, j, p, rfl, ha⟩ := t4zo_bad L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT hbad
  obtain ⟨V, hV, hxV, hVU, D, hD, hDV, hcl⟩ := h s j p ha hs U hU hx₀
  exact ⟨V, hV, hxV, hVU, D, hD, fun y hy => ⟨(hDV y hy).1,
    t4zo_good_of_A L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT (hDV y hy).2⟩, hcl⟩

end GWMemoir
