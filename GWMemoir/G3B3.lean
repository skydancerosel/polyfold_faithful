import GWMemoir.G3B2

/-!
# Families of 24 vectors over a chart, read as the forms on the tori

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6 (p. 96), read through the
2021 book, Definitions 2.6.6 and 17.7.1.

* `G3bRd`: a family of 24 forms on one surface which is the pull-back of the family
  `g3Form N J₀ e₀ τ` by an isomorphism onto a torus `T_τ`.
* **`g3b_form_iso`**: an isomorphism `T_τ → T_τ'` carries the family over `τ'` to the family over
  `τ`, up to the order; **`G3bRd.rel`**: the same for an isomorphism of stable maps between two
  surfaces with such families.
* **`g3b_equiv`**: vectors over two charts which are read in this way are carried to each other by
  the maps `T_h`, up to the order.
* **`g3b_scPlus`**: `q ↦ (q, W(q))` with an sc-smooth `W : O → X¹` is a local sc⁺-section;
  **`g3b_sections`**: local sc⁺-sections representing 24 vectors up to the order.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Function Filter
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.StrongBundle
open Polyfold.GCT BasicConstruction GroupoidStr

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The families of forms on the tori under isomorphisms -/

section Rd

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (N : G3Num) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E) (e₀ : E)

include hsq in
/-- **An isomorphism of tori carries the family of forms to itself**, up to the order. -/
theorem g3b_form_iso {τ τ' : G1ybSh} (f : (g1yb_surf τ).Iso (g1yb_surf τ')) :
    ∃ π : Equiv.Perm (Fin 24), ∀ l,
      f.pullbackForm (g3Form N J₀ e₀ τ' (π l)) = g3Form N J₀ e₀ τ l := by
  obtain ⟨M, hM, rfl⟩ : ∃ (M : Matrix.SpecialLinearGroup (Fin 2) ℤ) (h : M • τ = τ'),
      g1yb_iso M h = f := ⟨_, _, g1yb_iso_mat f⟩
  obtain ⟨π, hπ⟩ := N.br_smul M τ
  refine ⟨π, fun l => ?_⟩
  subst hM
  refine (g2d_pull_ofVal hsq M rfl _).trans (congrArg _ (funext fun x => ?_))
  refine (congrArg (g2d_mul J₀ (conj (g1yb_c M τ)))
    (congrArg₂ (fun (r : ℝ) (z : ℂ) => r • g2d_mul J₀ (conj z) e₀) (N.kap_smul M τ x)
      (hπ l))).trans ?_
  rw [map_smul, ← g2d_mul_mul hsq, ← map_mul, mul_inv_cancel_left₀ (g1yb_c_ne M τ)]

/-- **A family of 24 forms read on a torus**: the pull-back of `g3Form N J₀ e₀ τ` by an isomorphism
`X ≅ T_τ`. -/
def G3bRd (J₀ : E →L[ℝ] E) (s : Fin 24 → G2dSig E) : Prop :=
  ∃ (X : NodalSurface 1) (τ : G1ybSh) (u : X.Iso (g1yb_surf τ)), ∀ l,
    s l = ⟨X, u.pullbackForm (g3Form N J₀ e₀ τ l)⟩

variable {N e₀}
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {k : ℕ} {d : ℝ}

/-- `u^* (u⁻¹)^* θ = θ`. -/
lemma g3b_pull_symm {X Y : NodalSurface 1} (u : X.Iso Y) (θ : Form E X) :
    u.pullbackForm (u.symm.pullbackForm θ) = θ := by
  rw [← NodalSurface.Iso.pullbackForm_trans]
  have e : u.trans u.symm = NodalSurface.Iso.refl X := by
    cases u
    simp [NodalSurface.Iso.trans, NodalSurface.Iso.symm, NodalSurface.Iso.refl]
  rw [e]
  exact g2d_pull_refl θ

include hsq in
/-- **Isomorphisms of stable maps carry such families to each other**, up to the order. -/
theorem G3bRd.rel {m : GWMor om 1 k d} {s s' : Fin 24 → G2dSig E} (hs : G3bRd N e₀ J₀ s)
    (hs' : G3bRd N e₀ J₀ s') (hd : (s 0).1 = m.1.dom) (hd' : (s' 0).1 = m.2.1.dom) :
    ∃ π : Equiv.Perm (Fin 24), ∀ l, G2dRel m (s l) (s' (π l)) := by
  obtain ⟨X, τ, u, hu⟩ := hs
  obtain ⟨X', τ', u', hu'⟩ := hs'
  obtain rfl : X = m.1.dom := by rw [hu 0] at hd; exact hd
  obtain rfl : X' = m.2.1.dom := by rw [hu' 0] at hd'; exact hd'
  obtain ⟨π, hπ⟩ := g3b_form_iso N hsq e₀ (u.symm.trans (m.2.2.φ.trans u'))
  refine ⟨π, fun l => ⟨_, _, hu l, hu' (π l), ?_⟩⟩
  rw [← hπ l, NodalSurface.Iso.pullbackForm_trans, NodalSurface.Iso.pullbackForm_trans,
    g3b_pull_symm]

end Rd

/-! ## 2. Vectors over the charts -/

section Ch

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {k : ℕ} {d : ℝ} {Ob : Set (StableMap om 1 k d)}
  {hfin : ∀ α ∈ Ob, ∀ β ∈ Ob, Finite (StableMap.Iso α β)}
  {Φ : GwIsoFormFam}

/-- The reading of a vector is a form on the domain of the object. -/
theorem g3b_sg_dom {Ψ : (gwSub Ob hfin).Uniformizer} (C : G2dCh Ψ Φ) (q : Ψ.O) {ξ : Φ.X 0}
    (hξ : ξ ∈ gwIsoFB_L Φ (C.a q).down.1) : (C.sg q ξ).1 = (Ψ.obj q).1.dom := by
  obtain ⟨θ, θ', h, -, -⟩ := C.sg_rel 1 q ξ hξ
  rw [h]
  exact congrArg (fun α => α.1.dom) (Ψ.src_mor (1, q))

variable {N : G3Num} {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E) {e₀ : E}
  {κ : Type*} {Ψ : κ → (gwSub Ob hfin).Uniformizer} (C : ∀ i, G2dCh (Ψ i) Φ)
  (HI : ∀ i j (h : (Ψ i).Trans (Ψ j)), G2dIso (C i) (C j) h)

include hsq in
/-- **Vectors read as the forms on tori are carried to each other by `T_h`**, up to the order. -/
theorem g3b_equiv {i j : κ} (h : (Ψ i).Trans (Ψ j)) {v : Fin 24 → (C i).data.rep.L h.src}
    {w : Fin 24 → (C j).data.rep.L h.tgt}
    (hv : G3bRd N e₀ J₀ fun l => (C i).sg h.src (v l).1.down)
    (hw : G3bRd N e₀ J₀ fun l => (C j).sg h.tgt (w l).1.down) :
    ∃ π : Equiv.Perm (Fin 24), ∀ l, (g2dCoc C HI).T i j h (v l) = w (π l) := by
  obtain ⟨π, hπ⟩ := G3bRd.rel hsq (m := h.mor.1) hv hw
    ((g3b_sg_dom (C i) h.src (v 0).2).trans (congrArg (fun α => α.1.dom) h.src_mor).symm)
    ((g3b_sg_dom (C j) h.tgt (w 0).2).trans (congrArg (fun α => α.1.dom) h.tgt_mor).symm)
  exact ⟨π, fun l => Subtype.ext (g2dCoc_eq C HI (w (π l)).2 (hπ l))⟩

/-- **Over a transition of one chart to itself the maps `T_h` are the action.** -/
theorem g3b_equiv_self {i : κ} {v : ∀ q, Fin 24 → (C i).data.rep.L q} {P : (Ψ i).O → Prop}
    (hv : ∀ (g : (Ψ i).G) (q : (Ψ i).O), P q → ∃ π : Equiv.Perm (Fin 24), ∀ l,
      (C i).act g 0 (v q l).1.down = (v (g • q) (π l)).1.down)
    (h : (Ψ i).Trans (Ψ i)) (hP : P h.src) :
    ∃ π : Equiv.Perm (Fin 24), ∀ l, (g2dCoc C HI).T i i h (v h.src l) = v h.tgt (π l) := by
  obtain ⟨⟨g, q⟩, rfl⟩ := (Ψ i).hat_bijective.2 h
  obtain ⟨π, hπ⟩ := hv g q hP
  exact ⟨π, fun l => Subtype.ext (((g2dCoc C HI).T_hat i g q (v q l)).trans
    (ULift.ext _ _ (hπ l)))⟩

/-! ## 3. Local sc⁺-sections -/

variable {Ψ₁ : (gwSub Ob hfin).Uniformizer} (C₁ : G2dCh Ψ₁ Φ)

/-- **`q ↦ (q, W(q))` is a local sc⁺-section** for an sc-smooth `W : V → X¹`. -/
theorem g3b_scPlus {V : Set Ψ₁.O} (hV : IsOpen V) {W : Ψ₁.O → Φ.X.shift 0}
    (hW : Ψ₁.P.IsScSmoothOn (g2dSc Φ.X.shift) W V) {s : Ψ₁.O → C₁.data.K}
    (hs : ∀ q ∈ V, C₁.data.p (s q) = q)
    (hs' : ∀ q ∈ V, C₁.data.ι (s q) = ULift.up (Φ.X.toBase 1 (W q))) :
    C₁.data.B.IsScPlusSectionOn s V := by
  classical
  have hx : ∀ q ∈ V, g2dx Φ (s q) = Φ.X.toBase 1 (W q) := fun q hq =>
    congrArg ULift.down (hs' q hq)
  have hone : ∀ q ∈ V, s q ∈ (g2dB Φ C₁.a_smooth).oneSet := fun q hq =>
    (g2d_mem_oneSet Φ C₁.a_smooth _).2 ⟨W q, (hx q hq).symm⟩
  have hz : ∀ q, g2dMk Φ (a := C₁.a) q 0 (Submodule.zero_mem _) ∈ (g2dB Φ C₁.a_smooth).oneSet :=
    fun q => (g2d_mem_oneSet Φ C₁.a_smooth _).2 ⟨0, map_zero _⟩
  let G : Ψ₁.O → (g2dB Φ C₁.a_smooth).One := fun q =>
    if h : s q ∈ (g2dB Φ C₁.a_smooth).oneSet then (g2dB Φ C₁.a_smooth).oneMk (s q) h
    else (g2dB Φ C₁.a_smooth).oneMk _ (hz q)
  have hG : ∀ q ∈ V, (g2dB Φ C₁.a_smooth).oneVal (G q) = s q := fun q hq => by
    simp only [G, dif_pos (hone q hq)]
    exact (g2dB Φ C₁.a_smooth).oneVal_oneMk _ _
  refine ⟨hs, G, hG, g2d_toK1 Φ C₁.a_smooth ?_ ?_⟩
  · refine ((Ψ₁.P.isScSmoothMap_id).mono hV (subset_univ _)).congr fun q hq => ?_
    rw [hG q hq]
    exact (hs q hq).symm
  · refine hW.congr fun q hq => Φ.X.toBase_injective 1 ?_
    exact ((hx q hq).symm.trans (congrArg (g2dx Φ) (hG q hq).symm)).trans
      (g2dx1_val Φ C₁.a_smooth (G q)).symm

/-- **Local sc⁺-sections representing `n` vectors over a chart**, up to the order: if near `q₀` the
vectors are, up to the order, the values of sc-smooth maps `W_l` into `X¹`. -/
theorem g3b_sections {n : ℕ} (v : ∀ q, Fin n → C₁.data.rep.L q) {q₀ : Ψ₁.O} {V : Set Ψ₁.O}
    (hV : IsOpen V) (hq₀ : q₀ ∈ V) {W : Fin n → Ψ₁.O → Φ.X.shift 0}
    (hW : ∀ l, Ψ₁.P.IsScSmoothOn (g2dSc Φ.X.shift) (W l) V)
    (h : ∀ q ∈ V, ∃ π : Equiv.Perm (Fin n), ∀ l, Φ.X.toBase 1 (W l q) = (v q (π l)).1.down) :
    ∃ (V : Set Ψ₁.O) (s : Fin n → Ψ₁.O → C₁.data.K), IsOpen V ∧ q₀ ∈ V ∧
      (∀ l, C₁.data.B.IsScPlusSectionOn (s l) V) ∧
        ∀ q ∈ V, ∃ π : Equiv.Perm (Fin n), ∀ l, s l q = C₁.data.lift q (v q (π l)) := by
  classical
  let s : Fin n → Ψ₁.O → C₁.data.K := fun l q =>
    if hm : (ULift.up (Φ.X.toBase 1 (W l q)) : gwIsoFB_F Φ) ∈ C₁.data.rep.L q then
      C₁.data.lift q ⟨_, hm⟩ else C₁.data.lift q 0
  have hs : ∀ q ∈ V, ∀ l (w : C₁.data.rep.L q), Φ.X.toBase 1 (W l q) = w.1.down →
      s l q = C₁.data.lift q w := fun q _ l w hw => by
    have hw' : (ULift.up (Φ.X.toBase 1 (W l q)) : gwIsoFB_F Φ) = w.1 := ULift.ext _ _ hw
    have hm : (ULift.up (Φ.X.toBase 1 (W l q)) : gwIsoFB_F Φ) ∈ C₁.data.rep.L q := by
      rw [hw']; exact w.2
    simp only [s, dif_pos hm]
    exact congrArg _ (Subtype.ext hw')
  refine ⟨V, s, hV, hq₀, fun l => g3b_scPlus C₁ hV (hW l) (fun q hq => ?_) fun q hq => ?_,
    fun q hq => ?_⟩
  · obtain ⟨π, hπ⟩ := h q hq
    rw [hs q hq l _ (hπ l)]
    exact C₁.data.p_lift _ _
  · obtain ⟨π, hπ⟩ := h q hq
    rw [hs q hq l _ (hπ l)]
    exact (C₁.data.ι_lift _ _).trans (ULift.ext _ _ (hπ l).symm)
  · obtain ⟨π, hπ⟩ := h q hq
    exact ⟨π, fun l => hs q hq l _ (hπ l)⟩

end Ch

end GWMemoir
