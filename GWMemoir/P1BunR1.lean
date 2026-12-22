import GWMemoir.P1BunX7

/-!
# The far parts with a cut-off depending on a parameter

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.55,
pp. 57–60), Lemma 3.17 (pp. 72–74) and §4 (pp. 101–121).  The map of `GWMemoir.P1BunX7`

`ν ↦ Ω_l · Γ(ξ')⁻¹ ∘ dg ∘ D^*(Γ(ξ) ∘ ν)`

for a cut-off `Ω_l(y) = Ω(l, y)`, smooth in `(l, y)`, `l ∈ ℝ^d` near `l₀ ≠ 0`.  This occurs when a
corner chart with `a₁ ≠ 0` is read in the coordinate `y' = y / c(a₁)` at the second node: a fixed
cut-off in `y'` is a cut-off in `y` depending on `a₁`.

* `p1brcOut`, `p1brcOut_smooth`: the second coefficient;
* **`p1brc_exists_far`**: the map is given near a point by a family of fibre maps.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

local notation "S2D" => Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞

section Co

variable {d : ℕ} (zi : S2) (ε : ℝ) (g : HolAutS2) (Ω : (Fin d → ℝ) × S2 → ℝ)

/-- **`Ω_l · Γ⁻¹ ∘ dg ∘ retr`** at `g⁻¹(e)`, read at the end in the chart at `z_i`. -/
def p1brcOut (q : P1BvArg d) : E3 →L[ℝ] E2 :=
  Ω (q.2.1, (extChartAt 𝓘(ℝ, E2) zi).symm (sphere3.place zi ε q.1)) •
    p1bx7Out zi ε g (fun _ => 1) q

variable {zi ε g Ω} {q : P1BvArg d}

lemma p1brcOut_smooth
    (hΩ : ∀ y, ContMDiffAt (𝓘(ℝ, Fin d → ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℝ) ∞ Ω (q.2.1, y))
    (h : p1bvXc zi ε q ∈ s2Good jStd zi) :
    ContDiffAt ℝ ∞ (p1brcOut (d := d) zi ε g Ω) q := by
  have hy : ContMDiffAt 𝓘(ℝ, P1BvArg d) 𝓘(ℝ, E2) ∞
      (fun q : P1BvArg d => (extChartAt 𝓘(ℝ, E2) zi).symm (sphere3.place zi ε q.1)) q :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) q (contMDiff_s2_symm zi _)
      ((contDiff_place (X := sphere3) zi ε).comp contDiff_fst).contMDiff.contMDiffAt
  have hl : ContMDiffAt 𝓘(ℝ, P1BvArg d) 𝓘(ℝ, Fin d → ℝ) ∞ (fun q : P1BvArg d => q.2.1) q :=
    (contDiff_fst.comp contDiff_snd).contMDiff.contMDiffAt
  have h0 : ContDiffAt ℝ ∞ (fun q : P1BvArg d =>
      Ω (q.2.1, (extChartAt 𝓘(ℝ, E2) zi).symm (sphere3.place zi ε q.1))) q :=
    contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (I' := 𝓘(ℝ, Fin d → ℝ).prod 𝓘(ℝ, E2)) q
      (hΩ _) (hl.prodMk hy))
  exact h0.smul (p1bx7Out_smooth contMDiff_const h)

lemma p1brcL_smul (Ω' : S2 → ℝ) (ξ : Section E2 sphere3) (y : S2) (v : E3) :
    p1bx7L g Ω' ξ y v = Ω' y • p1bx7L g (fun _ => 1) ξ y v := by
  change Ω' y • (_ : E2) = Ω' y • (1 : ℝ) • (_ : E2)
  rw [one_smul]

variable {As : SectionAtlas (E := E2) sphere3 ncMU} (i : Fin As.nd) (p : ℝ × ℝ)
  (ξ : Section E2 sphere3) (l : Fin d → ℝ)

lemma p1brcOut_rd
    (hdom : p1bvXc (d := d) (As.center i) (As.ε i) (p, l, p1bvRd As ξ i p) ∈ s2Dom (As.center i))
    (v : E3) :
    p1brcOut (As.center i) (As.ε i) g Ω (p, l, p1bvRd As ξ i p) v =
      tangentCoordChange 𝓘(ℝ, E2) (sphere3.discPt (As.center i) (As.ε i) p : S2) (As.center i)
        (sphere3.discPt (As.center i) (As.ε i) p : S2)
        (p1bx7L g (fun y => Ω (l, y)) ξ (sphere3.discPt (As.center i) (As.ε i) p : S2) v) := by
  have h := p1bx7Out_rd (g := g) (Ω := fun _ => 1) ξ p i hdom v
  refine Eq.trans ?_ (congrArg (tangentCoordChange 𝓘(ℝ, E2)
    (sphere3.discPt (As.center i) (As.ε i) p : S2) (As.center i)
      (sphere3.discPt (As.center i) (As.ε i) p : S2))
    (p1brcL_smul (g := g) (fun y => Ω (l, y)) ξ _ v)).symm
  refine Eq.trans ?_ (map_smul _ _ _).symm
  exact congrArg (Ω (l, (sphere3.discPt (As.center i) (As.ε i) p : S2)) • ·) h

end Co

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
/-- **The far part with a cut-off depending on a parameter**, near a point. -/
theorem p1brc_exists_far (GS : GlueData As) {u₀ : (parDom V W) 0} {G : Set ((parDom V W) 0)}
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
    (g : HolAutS2) {Ω : (Fin d → ℝ) × S2 → ℝ} (hΩ : ∀ b ∈ Λl, ∀ y,
      ContMDiffAt (𝓘(ℝ, Fin d → ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℝ) ∞ Ω (b, y))
    {Λ : Set Pa} (hΛ : IsOpen Λ) {Nf : Pa × S2 → S2}
    (hNf : ∀ κ ∈ Λ, ∀ y, ContMDiffAt (𝓘(ℝ, Pa).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ Nf (κ, y))
    {D : Pa → S2D} (hD : ∀ κ ∈ Λ, ∀ y, D κ y = Nf (κ, y))
    {κ : (parDom V W) 0 → Pa} (hκ : IsScSmooth (E := parDom V W) (F := ScBanach.const Pa) G κ)
    (hκ₀ : κ u₀ ∈ Λ) :
    ∃ G' : Set ((parDom V W) 0), IsOpen G' ∧ u₀ ∈ G' ∧ G' ⊆ G ∧ MapsTo κ G' Λ ∧
      ∃ R : (parDom V W) 0 → (FS) 0 →L[ℝ] (FS) 0, P1BvFib G' R ∧
        ∀ u ∈ G', ∀ (ν : Form E2 sphere3) (w : (FS) 0),
          IsAntiOff jStd sphere3 ncMU (p1bx7F g (fun y => Ω (l u, y)) (D (κ u)) (ξ u) (ξ' u) ν) →
          IsFormRep (A := As) (δ := δs) (h0 := h0s) (hmono := hmonos) ν w.1 →
          IsFormRep (A := As) (δ := δs) (h0 := h0s) (hmono := hmonos)
            (p1bx7F g (fun y => Ω (l u, y)) (D (κ u)) (ξ u) (ξ' u) ν) (R u w).1 := by
  have h1 : (fun _ => 1 : Fin 1 → ℝ) ≠ 0 := fun e => one_ne_zero (congrFun e 0)
  obtain ⟨g₁, e₁, he₁, H₁⟩ := p1bv_exists_coef (E' := E2) (E'' := E3) hAs (hc u₀ hu₀).1 h1
    (f := fun i => p1bx7In (As.center i) (As.ε i))
    (Ω := fun i => p1bvXc (As.center i) (As.ε i) ⁻¹' s2Good jStd (As.center i))
    (fun i => isOpen_s2Good.preimage contDiff_p1bvXc.continuous)
    (fun i q hq => (p1bx7In_smooth (s2Good_sub jStd _ hq)).contDiffWithinAt) hs
  obtain ⟨g₂, e₂, he₂, H₂⟩ := p1bv_exists_coef (E' := E3) (E'' := E2) hAs (hc' u₀ hu₀).1 hl₀'
    (f := fun i => p1brcOut (As.center i) (As.ε i) g Ω)
    (Ω := fun i => (p1bvXc (As.center i) (As.ε i) ⁻¹' s2Good jStd (As.center i)) ∩
      (fun q : P1BvArg d => q.2.1) ⁻¹' Λl)
    (fun i => (isOpen_s2Good.preimage contDiff_p1bvXc.continuous).inter
      (hΛl.preimage (continuous_fst.comp continuous_snd)))
    (fun i q hq => (p1brcOut_smooth (hΩ _ hq.2) hq.1).contDiffWithinAt)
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
    have f3 := p1bv_coef_rep_id (hA := hAs) (G := GS) (L := p1bx7L g (fun y => Ω (l u, y)) (ξ' u)) c2' (l u)
      (fun i p hp k r => by
        obtain ⟨k1, k2⟩ := H₂ i p hp (l u) (p1bvRd As (ξ' u) i p)
          (by have h5 := hu.2.2.2.2; change ‖((m' u).1 : Fin d → ℝ) - l u₀‖ < e₂ at h5; rwa [hl' u] at h5)
          (p1bv_near c1' (hc' u₀ hu₀).1 c2' (hc' u₀ hu₀).2 hu.2.2.2.1 i hp)
        exact (k2 k _).trans (congrArg (crd k)
          (p1brcOut_rd i p (ξ' u) (l u) (s2Good_sub jStd _ k1.1) _))) f2
    replace f3 := (congrArg (fun q : (CD) 0 => IsFormRep (A := As) (δ := δs)
      (h0 := h0s) (hmono := hmonos) (p1bx7F g (fun y => Ω (l u, y)) (D (κ u)) (ξ u) (ξ' u) ν)
      (p1buC_clm g₂ hAs GS δs h0s hmonos q (T (κ u) 0
        (p1buC_clm (E' := E2) g₁ hAs GS δs h0s hmonos (m u) w.1)))) em'.symm).mp f3
    have hmem := formsSub_le jStd As δs h0s hmonos ⟨_, hν, f3⟩
    have hp := congrArg Subtype.val (hP _ hmem)
    exact (congrArg (fun r => IsFormRep (A := As) (δ := δs) (h0 := h0s) (hmono := hmonos)
      (p1bx7F g (fun y => Ω (l u, y)) (D (κ u)) (ξ u) (ξ' u) ν) r) hp).mpr f3

end Fam

end GWMemoir
