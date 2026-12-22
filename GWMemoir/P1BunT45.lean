import GWMemoir.P1BunT44

/-!
# Fibre maps near a point through a node with a general source fibre

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.50,
pp. 49–52), Lemma 3.17 (pp. 72–74) and §4 (pp. 101–121).  The fibre maps `NA`, `NB` of
`GWMemoir.P1BunT37` act on forms on two spheres.  Over the points of a corner chart where both
gluing parameters are `≠ 0` a form `F` on the chain is first glued at the second node, which gives
a form `dn_v F` on two spheres, and `NA` is applied to it; the inverse is `up_v ∘ NB`.  Here the
source is any sc-Banach space `Y` whose vectors represent forms on a nodal surface `X`.

* `P1BvgOps`: the operator families of the parts of `NA ∘ dn_v` and `up_v ∘ NB` which do not depend
  on the section;
* **`p1bvg_local`**: near `u₀` there are `A`, `B`, sc-smooth in all variables with their
  `[1]`-parts, such that `A` represents `NA ∘ dn_v` and `B` represents `up_v ∘ NB`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory TopologicalSpace
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-- The smooth diffeomorphisms of `S²`. -/
local notation "S2D" => Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞

section Loc

variable {As : SectionAtlas (E := E2) sphere3 ncMU} (hAs : DiscsInCharts As)
  (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs)
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {W : ScBanach} {d : ℕ}
  (π : P1BvtPar d) {m₀ : ℕ} {X : NodalSurface m₀} (Y : ScBanach) (Rp : Form E2 X → Y 0 → Prop)
  (An : Form E2 X → Prop)

local notation "FS" => s2FibSc jStd hAs δs h0s hmonos

/-- **The operator families of a gluing through one node with source `Y`**, near `v₀`, in the class
`IsScFam n` for every `n`: `F ↦ Θ_v^*(T ι (1 - χ)(dn_v F)₁)`, `F ↦ Hat(Q(dn_v F))`,
`φ ↦ up_v (U (Spl φ))`, `ζ ↦ up_v((1 - χ²) T retr (Θ_v⁻¹)^* ζ, 0)`. -/
structure P1BvgOps (a : V → ℂ) (Θ : V → S2D) (dn : V → Form E2 X → Form E2 twoSpheres)
    (up : V → Form E2 twoSpheres → Form E2 X) (v₀ : V) where
  B : Set V
  open_B : IsOpen B
  mem : v₀ ∈ B
  In : V → ScOperator Y (fibreBlocks (p1nsCst E3 As) δs h0s hmonos)
  Hq : V → ScOperator Y (fibreBlocks (p1nsCst E2 As) δs h0s hmonos)
  Us : V → ScOperator (fibreBlocks (p1nsCst E2 As) δs h0s hmonos) Y
  Ex : V → ScOperator (fibreBlocks (p1nsCst E3 As) δs h0s hmonos) Y
  hIn : ∀ n, IsScFam n V _ _ B In
  hHq : ∀ n, IsScFam n V _ _ B Hq
  hUs : ∀ n, IsScFam n V _ _ B Us
  hEx : ∀ n, IsScFam n V _ _ B Ex
  rIn : ∀ v ∈ B, ∀ F x, An F → Rp F x →
    IsFormRep (A := p1nsCst E3 As) (zwPull (Θ v) (p1bvIf (dn v F))) (In v 0 x)
  rHq : ∀ v ∈ B, ∀ F x, An F → Rp F x →
    IsFormRep (A := p1nsCst E2 As) (p1bvtHat (a v) (Θ v) (p1bvQf (dn v F))) (Hq v 0 x)
  rUs : ∀ v ∈ B, ∀ (φ : Form E2 sphere3) (x : (fibreBlocks (p1nsCst E2 As) δs h0s hmonos) 0),
    IsAntiOff p1bvJ0 sphere3 (fun _ => (0 : E2)) φ → IsFormRep (A := p1nsCst E2 As) φ x →
      Rp (up v (p1bvUf (p1bvtSpl (a v) (Θ v) φ))) (Us v 0 x)
  rEx : ∀ v ∈ B, ∀ (ζ : Form E3 sphere3) (x : (fibreBlocks (p1nsCst E3 As) δs h0s hmonos) 0),
    IsAntiOff jStd sphere3 ncMU (p1bvMl retrD (zwPull (Θ v).symm ζ)) →
      IsFormRep (A := p1nsCst E3 As) ζ x →
        Rp (up v (p1bvEf (zwPull (Θ v).symm ζ))) (Ex v 0 x)

/-- **The fibre map through a node near a point is given by ambient maps**, sc-smooth in all
variables on `[0]` and on `[1]`: `A(u)` represents `NA ∘ dn_v` and `B(u)` represents `up_v ∘ NB`. -/
theorem p1bvg_local (GS : GlueData As) {u₀ : (parDom V W) 0} {G : Set ((parDom V W) 0)}
    (hG : IsOpen G) (hu₀ : u₀ ∈ G) {m : (parDom V W) 0 → (p1buCX As d δs h0s hmonos) 0}
    (hm : IsScSmooth (E := parDom V W) (F := p1buCX As d δs h0s hmonos) G m)
    {ξ₀ : Section E2 sphere3} {η₀ : Section E2 twoSpheres} (hc₀ : IsContSection ncMU ξ₀)
    (hr₀ : IsRep (A := As) (δ := δs) (h0 := h0s) (hmono := hmonos) ξ₀ (m u₀).2)
    (hl₀ : (m u₀).1 ≠ 0)
    (hsm : ∀ᶠ l : Fin d → ℝ in 𝓝 ((m u₀).1 : Fin d → ℝ), π.SmAt l)
    {α : V → ℂ} {Θ : V → S2D} {dn : V → Form E2 X → Form E2 twoSpheres}
    {up : V → Form E2 twoSpheres → Form E2 X}
    (O : P1BvgOps (As := As) δs h0s hmonos Y Rp An α Θ dn up u₀.1)
    (hup : ∀ v F F', up v (F + F') = up v F + up v F')
    (hadd : ∀ F F' x x', Rp F x → Rp F' x' → Rp (F + F') (x + x'))
    (hdn : ∀ v ∈ O.B, ∀ F, An F → α v ∈ t4kΛ →
      IsAntiOff jStd sphTree2.X ntCentre2.fold (dn v F : Form E2 sphTree2.X))
    (H₀ : P1BvtBase (π.a ((m u₀).1 : Fin d → ℝ)) (π.Θ ((m u₀).1 : Fin d → ℝ)) η₀
      (π.N ((m u₀).1 : Fin d → ℝ)) ξ₀)
    (hxc : ∀ i, ∀ p ∈ closedDisc, (p1bvPl (As.center i) (As.ε i) p, p1bvRd As ξ₀ i p) ∈
      s2Good jStd (As.center i)) :
    ∃ G' : Set ((parDom V W) 0), IsOpen G' ∧ u₀ ∈ G' ∧ G' ⊆ G ∧
      ∃ (A : (parDom V W) 0 → Y 0 →L[ℝ] (FS) 0)
        (Bm : (parDom V W) 0 → (FS) 0 →L[ℝ] Y 0), P1BvFib G' A ∧ P1BvFib G' Bm ∧
      ∀ u ∈ G', ∀ (ξ : Section E2 sphere3) (η : Section E2 twoSpheres) (N : HolAutS2),
        π.a ((m u).1 : Fin d → ℝ) = α u.1 → π.Θ ((m u).1 : Fin d → ℝ) = Θ u.1 →
        π.N ((m u).1 : Fin d → ℝ) = N →
        IsContSection ncMU ξ → IsRep (A := As) (δ := δs) (h0 := h0s) (hmono := hmonos) ξ (m u).2 →
        ∀ H : P1BvtBase (α u.1) (Θ u.1) η N ξ,
          (∀ F w, An F → Rp F w →
            IsFormRep (A := As) (δ := δs) (h0 := h0s) (hmono := hmonos) (p1bvtNA H (dn u.1 F))
              (A u w).1) ∧
          (∀ (ϖ : Form E2 sphere3) (w : (FS) 0), IsAntiOff jStd sphere3 ncMU ϖ →
            IsFormRep (A := As) (δ := δs) (h0 := h0s) (hmono := hmonos) ϖ w.1 →
            Rp (up u.1 (p1bvtNB H ϖ)) (Bm u w)) := by
  -- the coefficients
  obtain ⟨g₁, g₂, k₁, k₂, ε, hε, hcoef⟩ := p1bvt_exists_coefs (π := π) hAs hc₀ hl₀ hsm
    H₀ hxc
  have hFs : FormsDense jStd As δs h0s hmonos := ncM_formsDense δs h0s hmonos jStd As hAs
  obtain ⟨P, hP⟩ := p1bu1_exists_fibProj (X := sphere3) rfl sphere3_chartsOnto contMDiff_ncMU jStd
    As hAs δs h0s hmonos hFs
  -- the neighbourhood
  have hmc : ContinuousOn m G := hm.isSc1.isSc0.continuousOn_base
  set G' : Set ((parDom V W) 0) := G ∩ ((fun u => (u.1, m u)) ⁻¹'
    {q : V × (p1buCX As d δs h0s hmonos) 0 | q.1 ∈ O.B ∧
      ‖q.2.1 - (m u₀).1‖ < ε ∧ ‖q.2.2 - (m u₀).2‖ * (s2SupK As + 1) < ε}) with hG'
  have hG'o : IsOpen G' := by
    refine ContinuousOn.isOpen_inter_preimage (continuous_fst.continuousOn.prodMk hmc) hG ?_
    have o₁ : IsOpen {q : V × (p1buCX As d δs h0s hmonos) 0 | q.1 ∈ O.B} :=
      O.open_B.preimage continuous_fst
    have o₂ : IsOpen {q : V × (p1buCX As d δs h0s hmonos) 0 | ‖q.2.1 - (m u₀).1‖ < ε} :=
      isOpen_lt ((continuous_fst.comp continuous_snd).sub continuous_const).norm continuous_const
    have o₃ : IsOpen {q : V × (p1buCX As d δs h0s hmonos) 0 |
        ‖q.2.2 - (m u₀).2‖ * (s2SupK As + 1) < ε} :=
      isOpen_lt ((((continuous_snd.comp continuous_snd).sub continuous_const).norm).mul
        continuous_const) continuous_const
    exact o₁.inter (o₂.inter o₃)
  have hu₀' : u₀ ∈ G' := by
    refine ⟨hu₀, ⟨O.mem, ?_, ?_⟩⟩
    · rw [sub_self, norm_zero]; exact hε
    · rw [sub_self, norm_zero, zero_mul]; exact hε
  have hG'G : G' ⊆ G := inter_subset_left
  have hm' : IsScSmooth (E := parDom V W) (F := p1buCX As d δs h0s hmonos) G' m :=
    hm.of_subset (relOpen_of_isOpen hG'o).isScDomain hG'G
  -- the two maps
  let A : (parDom V W) 0 → Y 0 →L[ℝ] (FS) 0 := fun u =>
    (P 0).comp (((p1buC_clm g₁ hAs GS δs h0s hmonos (m u)).comp (O.In u.1 0)) +
      ((p1buC_clm g₂ hAs GS δs h0s hmonos (m u)).comp (O.Hq u.1 0)))
  let Bm : (parDom V W) 0 → (FS) 0 →L[ℝ] Y 0 := fun u =>
    ((O.Us u.1 0).comp
        ((p1buC_clm (E' := E2) k₂ hAs GS δs h0s hmonos (m u)).comp (p1ncbIncl hFs 0))) +
      ((O.Ex u.1 0).comp
        ((p1buC_clm (E' := E2) k₁ hAs GS δs h0s hmonos (m u)).comp (p1ncbIncl hFs 0)))
  have hA : P1BvFib G' A := by
    refine P1BvFib.comp hG'o (P1BvFib.op hG'o P) (P1BvFib.add hG'o ?_ ?_)
    · exact P1BvFib.comp hG'o (P1BvFib.coef g₁ hAs GS δs h0s hmonos hG'o hm')
        (P1BvFib.fam hG'o O.open_B O.hIn fun u hu => hu.2.1)
    · exact P1BvFib.comp hG'o (P1BvFib.coef g₂ hAs GS δs h0s hmonos hG'o hm')
        (P1BvFib.fam hG'o O.open_B O.hHq fun u hu => hu.2.1)
  have hB : P1BvFib G' Bm := by
    refine P1BvFib.add hG'o ?_ ?_
    · exact P1BvFib.comp hG'o (P1BvFib.fam hG'o O.open_B O.hUs fun u hu => hu.2.1)
        (P1BvFib.comp hG'o (P1BvFib.coef (E' := E2) k₂ hAs GS δs h0s hmonos hG'o hm')
          (P1BvFib.op hG'o (p1ncbIncl hFs)))
    · exact P1BvFib.comp hG'o (P1BvFib.fam hG'o O.open_B O.hEx fun u hu => hu.2.1)
        (P1BvFib.comp hG'o (P1BvFib.coef (E' := E2) k₁ hAs GS δs h0s hmonos hG'o hm')
          (P1BvFib.op hG'o (p1ncbIncl hFs)))
  refine ⟨G', hG'o, hu₀', hG'G, A, Bm, hA, hB, fun u hu ξ η N ha hΘ hN hc hr H => ?_⟩
  set l : Fin d → ℝ := (m u).1 with hl
  have H' : P1BvtBase (π.a l) (π.Θ l) η (π.N l) ξ := by rw [ha, hΘ, hN]; exact H
  have hcf := hcoef l ξ η H' hu.2.2.1 fun i p hp => p1bv_near hc hc₀ hr hr₀ hu.2.2.2 i hp
  have huB : u.1 ∈ O.B := hu.2.1
  constructor
  · intro F w hF hw
    have e1 := O.rIn u.1 huB F w hF hw
    have e2 := O.rHq u.1 huB F w hF hw
    have f1 := p1bv_coef_rep_id (hA := hAs) (G := GS) hr l
      (fun i p hp => (hcf i p hp).1) e1
    have f2 := p1bv_coef_rep_id (E' := E2) (hA := hAs) (G := GS) hr l
      (fun i p hp => (hcf i p hp).2.1) e2
    have f3 := f1.add f2
    have e : (fun y : S2 => (p1bvtL1 π l η ξ y).comp (zwPull (Θ u.1)
        (p1bvIf (dn u.1 F)) y) : Form E2 sphere3) + (fun y : S2 => (p1bvtL2 π l η ξ y).comp
          (p1bvtHat (α u.1) (Θ u.1) (p1bvQf (dn u.1 F)) y) : Form E2 sphere3) =
        p1bvtNA H' (dn u.1 F) := by
      rw [p1bvtNA_eq H' (dn u.1 F), p1bvQf_eq, ha, hΘ]
      rfl
    replace f3 := (congrArg (fun r => IsFormRep (A := As) (δ := δs) (h0 := h0s)
      (hmono := hmonos) r _) e).mp f3
    have hmem := formsSub_le jStd As δs h0s hmonos
      ⟨_, p1bvtNA_anti H' (hdn u.1 huB F hF H.ha), f3⟩
    have hp := congrArg Subtype.val (hP _ hmem)
    have h := (congrArg (fun r => IsFormRep (A := As) (δ := δs) (h0 := h0s) (hmono := hmonos)
      (p1bvtNA H' (dn u.1 F)) r) hp).mpr f3
    have e' : p1bvtNA H' (dn u.1 F) = p1bvtNA H (dn u.1 F) := by
      subst hN
      exact p1bvtNA_cast ha hΘ H' H _
    rw [e'] at h
    exact h
  · intro ϖ w hϖ hw
    have e1 := p1bv_coef_rep_cst (E'' := E3) (hA := hAs) (G := GS) hr l
      (fun i p hp => (hcf i p hp).2.2.1) hw
    have e2 := p1bv_coef_rep_cst (E'' := E2) (hA := hAs) (G := GS) hr l
      (fun i p hp => (hcf i p hp).2.2.2) hw
    have f2 := O.rUs u.1 huB _ _ (p1bvtK2_anti H' hϖ) e2
    have f1 := O.rEx u.1 huB _ _ (by rw [← hΘ]; exact p1bvtK1_anti H' hϖ) e1
    have f3 := hadd _ _ _ _ f2 f1
    rw [← hup] at f3
    have e : p1bvtNB H ϖ = p1bvtNB H' ϖ := by
      subst hN
      exact (p1bvtNB_cast ha hΘ H' H ϖ).symm
    rw [e, p1bvtNB_eq' H' ϖ, ha, hΘ]
    exact f3

end Loc

end GWMemoir
