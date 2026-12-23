import GWMemoir.P1Zf7
import GWMemoir.P1OrjL9

/-!
# The local comparison of charts of two families

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.13 (p. 72: the
transition sets are M-polyfolds, `s` and `t` are local sc-diffeomorphisms), for uniformizers which
need not belong to one family of stable maps.

A chart is an M-polyfold `P` on a space `O` with a map `o` from `O` to the stable maps.

* `P1zfLocAt P₁ o₁ P₂ o₂ q q'`: near `q` there is an sc-diffeomorphism `τ` of an open
  neighbourhood onto an open set with `τ(q) = q'` and `o₁(x) ≅ o₂(τ x)`;
* `P1zfLoc P₁ o₁ P₂ o₂`: this at every pair of points with isomorphic objects;
* `P1zfLocAt.symm`, `P1zfLoc.symm`;
* **`p1zf_localTrans_iff`**: for two uniformizers of one category this is the local transition
  property `T4gLocalTrans` of Theorem 3.13;
* `p1zf_locAt_of_P1g2LocAt`: the local form of the transitions of a family `P1GData2`;
* **`p1zf_locAt_of_charts`**: two points with isomorphic objects which have local charts into models
  at smooth centres, for uniformizers of two categories.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The relation -/

section Rel

variable {d : ℝ} {O₁ O₂ : Type 1} [TopologicalSpace O₁] [T2Space O₁] [ParacompactSpace O₁]
  [TopologicalSpace O₂] [T2Space O₂] [ParacompactSpace O₂]
  (P₁ : MPolyfold O₁) (o₁ : O₁ → StableMap omS2 3 3 d)
  (P₂ : MPolyfold O₂) (o₂ : O₂ → StableMap omS2 3 3 d)

/-- **The local comparison of two charts at a pair of points**: an sc-diffeomorphism `τ` of an open
neighbourhood of `q` onto an open set, with `τ(q) = q'` and `o₁(x) ≅ o₂(τ x)`. -/
def P1zfLocAt (q : O₁) (q' : O₂) : Prop :=
  ∃ (V : Set O₁) (τ : O₁ → O₂) (g : O₂ → O₁), IsOpen V ∧ q ∈ V ∧ τ q = q' ∧
    (∀ x ∈ V, Nonempty (StableMap.Iso (o₁ x) (o₂ (τ x)))) ∧ P₁.IsScDiffeoOn P₂ τ g V (τ '' V)

/-- **The local comparison of two charts** at every pair of points with isomorphic objects. -/
def P1zfLoc : Prop :=
  ∀ q q', Nonempty (StableMap.Iso (o₁ q) (o₂ q')) → P1zfLocAt P₁ o₁ P₂ o₂ q q'

variable {P₁ o₁ P₂ o₂}

theorem P1zfLocAt.symm {q : O₁} {q' : O₂} (h : P1zfLocAt P₁ o₁ P₂ o₂ q q') :
    P1zfLocAt P₂ o₂ P₁ o₁ q' q := by
  obtain ⟨V, τ, g, hV, hq, rfl, hi, hd⟩ := h
  have e : g '' (τ '' V) = V := hd.symm.image_eq
  refine ⟨τ '' V, g, τ, hd.isOpen_target, mem_image_of_mem τ hq, hd.left_inv q hq, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [hd.left_inv x hx]
    obtain ⟨f⟩ := hi x hx
    exact ⟨f.symm⟩
  · rw [e]; exact hd.symm

theorem P1zfLoc.symm (h : P1zfLoc P₁ o₁ P₂ o₂) : P1zfLoc P₂ o₂ P₁ o₁ := fun q q' ⟨f⟩ =>
  (h q' q ⟨f.symm⟩).symm

/-- No isomorphic objects. -/
theorem p1zf_loc_of_isEmpty (h : ∀ q q', IsEmpty (StableMap.Iso (o₁ q) (o₂ q'))) :
    P1zfLoc P₁ o₁ P₂ o₂ := fun q q' ⟨f⟩ => ((h q q').false f).elim

end Rel

/-! ## 2. Two uniformizers of one category -/

section Cat

variable {d : ℝ} {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 d)}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}

/-- **The local comparison is the local transition property of Theorem 3.13.** -/
theorem p1zf_localTrans_iff (Φ Φ' : (t4gCat Ob haut).Uniformizer) :
    T4gLocalTrans Ob haut Φ Φ' ↔
      P1zfLoc Φ.P (fun q => (Φ.obj q).1) Φ'.P (fun q => (Φ'.obj q).1) := by
  constructor
  · intro H q q' h
    obtain ⟨t, rfl, rfl⟩ := (t4g_trans_exists_iff q q').2 h
    exact H t
  · intro H t
    exact H t.src t.tgt (t4g_iso_of_trans t)

end Cat

/-! ## 3. The local form in a family -/

section Fam

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC)

/-- The chart `i` of the family: the objects. -/
abbrev p1zfo (i : P1GIdx nN nT nC) (q : (p1g2Psi D i).O) : StableMap omS2 3 3 D.d :=
  ((p1g2Psi D i).obj q).1

variable {D}

theorem p1zf_locAt_of_P1g2LocAt {i i' : P1GIdx nN nT nC} {q : (p1g2Psi D i).O}
    {q' : (p1g2Psi D i').O} (h : P1g2LocAt D i i' q)
    (hi : Nonempty (StableMap.Iso (p1zfo D i q) (p1zfo D i' q'))) :
    P1zfLocAt (p1g2Psi D i).P (p1zfo D i) (p1g2Psi D i').P (p1zfo D i') q q' := by
  obtain ⟨W, g, hq, hW, hd⟩ := h
  obtain ⟨f⟩ := hi
  have := p1g2_hG D i'
  exact ⟨W, p1nstTau (p1g2Psi D i) (p1g2Psi D i'), g, hd.isOpen_source, hq,
    (p1nstTau_eq_of_iso f).symm, fun x hx => p1nstTau_iso (hW hx), hd⟩

end Fam

/-! ## 4. Local charts into the models at smooth centres -/

section Charts

variable {d : ℝ} {ι₁ ι₂ : Type} {Ob₁ : ι₁ → Set (StableMap omS2 3 3 d)}
  {Ob₂ : ι₂ → Set (StableMap omS2 3 3 d)}
  {haut₁ : ∀ α ∈ ⋃ i, Ob₁ i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  {haut₂ : ∀ α ∈ ⋃ i, Ob₂ i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  {Φ₁ : (t4gCat Ob₁ haut₁).Uniformizer} {Φ₂ : (t4gCat Ob₂ haut₂).Uniformizer}

/-- **Two local charts into one model give the local comparison**: `τ = g₂ ∘ τ₁`. -/
theorem p1zf_locAt_of_locCharts {X₀ : Type*} [TopologicalSpace X₀] [T2Space X₀]
    [ParacompactSpace X₀] {P₀ : MPolyfold X₀} {Rep : StableMap omS2 3 3 d → X₀ → Prop}
    (hU : P1ggRepUniq Rep) (hI : P1ggRepIso Rep) {q : Φ₁.O} {q' : Φ₂.O}
    (hi : Nonempty (StableMap.Iso (Φ₁.obj q).1 (Φ₂.obj q').1))
    (H₁ : P1ggLocChart Φ₁ P₀ Rep q) (H₂ : P1ggLocChart Φ₂ P₀ Rep q') :
    P1zfLocAt Φ₁.P (fun x => (Φ₁.obj x).1) Φ₂.P (fun x => (Φ₂.obj x).1) q q' := by
  obtain ⟨W₁, τ₁, g₁, hq₁, hd₁, hr₁⟩ := H₁
  obtain ⟨W₂, τ₂, g₂, hq₂, hd₂, hr₂⟩ := H₂
  have e₀ : τ₁ q = τ₂ q' := hU _ _ _ _ hi (hr₁ q hq₁) (hr₂ _ hq₂)
  set W := W₁ ∩ τ₁ ⁻¹' (τ₂ '' W₂) with hW
  have hWo : IsOpen W := hd₁.isScSmoothOn.continuousOn.isOpen_inter_preimage
    hd₁.isOpen_source hd₂.isOpen_target
  have hqW : q ∈ W := ⟨hq₁, _, hq₂, e₀.symm⟩
  have hiso : ∀ x ∈ W, Nonempty (StableMap.Iso (Φ₁.obj x).1 (Φ₂.obj (g₂ (τ₁ x))).1) := by
    rintro x ⟨hx, w, hw, hwe⟩
    have h2 := hr₂ w hw
    rw [hwe, ← hd₂.left_inv w hw, hwe] at h2
    exact hI _ _ _ (hr₁ x hx) h2
  set Y := τ₁ '' W₁ ∩ g₁ ⁻¹' W with hY
  have hd₁' := hd₁.restrict hWo inter_subset_left
  have hYsub : Y ⊆ τ₂ '' W₂ := fun y hy => by
    have h1 := hy.2.2
    rw [mem_preimage] at h1
    obtain ⟨p, hp, hpy⟩ := hy.1
    rw [← hpy, hd₁.left_inv p hp] at h1
    rw [← hpy]
    exact h1
  have hYo : IsOpen Y :=
    hd₁.isScSmoothOn_inv.continuousOn.isOpen_inter_preimage hd₁.isOpen_target hWo
  have hd₂' := hd₂.symm.restrict hYo hYsub
  have hd := hd₂'.comp hd₁'
  refine ⟨W, g₂ ∘ τ₁, g₁ ∘ τ₂, hWo, hqW, ?_, hiso, ?_⟩
  · change g₂ (τ₁ q) = q'
    rw [e₀, hd₂.left_inv q' hq₂]
  · rw [hd.image_eq]
    exact hd

/-- **The local comparison at two points with local charts into models at smooth centres.** -/
theorem p1zf_locAt_of_charts {q : Φ₁.O} {q' : Φ₂.O}
    (hi : Nonempty (StableMap.Iso (Φ₁.obj q).1 (Φ₂.obj q').1))
    (H₁ : ∃ C, P1gcChartAt C Φ₁ q) (H₂ : ∃ C, P1gcChartAt C Φ₂ q') :
    P1zfLocAt Φ₁.P (fun x => (Φ₁.obj x).1) Φ₂.P (fun x => (Φ₂.obj x).1) q q' := by
  obtain ⟨C, H₁⟩ := H₁
  obtain ⟨C', R', hR', H₂⟩ := H₂
  -- `q` is represented at the centre of `q'`
  obtain ⟨z', hz'⟩ : ∃ z', p1ggcRep C' R' (Φ₂.obj q').1 z' := by
    obtain ⟨W, τ, g, hq, -, hr⟩ := H₂
    exact ⟨_, hr q' hq⟩
  obtain ⟨R, hR, H⟩ := p1g10_chartAt_chg H₁ (p1ggc_rep_of_iso hi.some hz')
  have hm : 0 < max R R' := lt_max_of_lt_left hR
  exact p1zf_locAt_of_locCharts (p1ggc_rep_uniq _) (p1ggc_rep_iso _) hi
    (p1ggc_locChart_mono hR hm (le_max_left _ _) H)
    (p1ggc_locChart_mono hR' hm (le_max_right _ _) H₂)

/-- **A point with a local chart into the model at a smooth centre has the domain `S²`** with three
marked points: its domain is isomorphic to `sphere3`. -/
theorem p1zf_dom_of_chart {q : Φ₁.O} (H : ∃ C, P1gcChartAt C Φ₁ q) :
    Nonempty ((Φ₁.obj q).1.dom.Iso sphere3) := by
  obtain ⟨C, R, hR, W, τ, g, hq, -, hr⟩ := H
  obtain ⟨-, φ, -⟩ := hr q hq
  exact ⟨φ⟩

end Charts

end GWMemoir
