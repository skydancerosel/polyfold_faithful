import GWMemoir.P1TSmInv8

/-!
# The inverse chart map `Ψ_sm → T`: the ambient map, its sc-smoothness, and its value

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.17 (pp. 72–74), for
the inverse of the chart map `τ : T → Ψ_sm` of `GWMemoir.P1TSmTo1`.

At a chart point `x = (w, ξ)` of `(ℝ²)³ ⊕ H₀` with parameters `α(x) = (a, κ)`:

* the input `X(x) = (enc(α(x), w), U(α(x)) ξ, 0, 0)` of the section builders (`p1tfiXm`), `U` the
  family of `p1tse_exists_xiFam`, `enc = p1tsEnc` (`d = 10`);
* the vector `v(x) = Far(F(X(x))) + Γ̃(a) SB(X(x))` of `E_c` (`p1tfiV`), with the operators
  `p1tvFar`, `p1tvNk` of `GWMemoir.P1TSmInv4`;
* the ambient map `x ↦ ((κ - κ₀, a), v(x))` into `(ℂ × ℂ^k) ⊕ E_c` (`p1tfiFm`), sc-smooth where
  `α` is (**`isScSmooth_p1tfiFm`**);
* **`p1tfi_pt`**: under the margin, `ρ = 1` and the two marked point conditions, `v(x)` is the
  vector `p1neVec` for the target map `T'_x`, and the hypotheses of `p1ne_gl_vec` hold.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold GWMemoir.Neck

noncomputable section

namespace GWMemoir

section Amb

variable (C : NTChart sphTree2 ntCentre2) (hEc : P1TripEc C) (h1 : ∀ j, (ntA2 C).s0 j = 1)
  {As : SectionAtlas (E := E2) sphere3 ncMU} (hAs : DiscsInCharts As) (δs : ℕ → ℝ)
  (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs) (GB : GlueData (p1nsCst E3 As))
  (gF gZ : P1nsCoef As 10)
  (U : ℂ × ℂ → ScOperator (blocks As δs h0s hmonos) (blocks (p1nsCst E3 As) δs h0s hmonos))
  (Γ : ℂ → ScOperator (blocks (p1nsCst E2 As) δs h0s hmonos)
    (blocks (p1NAtlas (ntA2 C) (p1nb_isStdNeck C)) C.δ C.h0 C.hmono))
  (κ₀ : ℂ)

set_option quotPrecheck false in
local notation "EX" => (ScBanach.const (E2 × E2 × E2)).prod (p1H0 hAs δs h0s hmonos)
set_option quotPrecheck false in
local notation "ET" => parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C)

/-- **The input of the section builders** at the chart point `x`. -/
def p1tfiXm (α : EX 0 → (ScBanach.const (ℂ × ℂ)) 0) (x : EX 0) :
    (p1nsX 10 As δs h0s hmonos) 0 :=
  (p1tsEnc (α x, x.1), U (α x) 0 x.2.1.1, 0, 0)

/-- **The vector `v(x)` of `E_c`.** -/
def p1tfiV (α : EX 0 → (ScBanach.const (ℂ × ℂ)) 0) (x : EX 0) : (ntEuSc C) 0 :=
  p1tvFar C hEc h1 hAs δs h0s hmonos 0
      (p1nsF hAs GB δs h0s hmonos gF (p1tfiXm hAs δs h0s hmonos U α x)) +
    p1tvNk C As Γ (α x).1 0 (p1nsSB GB δs h0s hmonos gZ 0 (p1tfiXm hAs δs h0s hmonos U α x))

/-- The parameters `(λ, a) = (κ - κ₀, (a))` of `T`. -/
def p1tfiPar (q : ℂ × ℂ) : ℂ × (Fin sphTree2.k → ℂ) := (q.2 - κ₀, fun _ => q.1)

/-- **The ambient map** `x ↦ ((κ - κ₀, a), v(x))`, `α(x) = (a, κ)`. -/
def p1tfiFm (α : EX 0 → (ScBanach.const (ℂ × ℂ)) 0) (x : EX 0) : ET 0 :=
  (p1tfiPar κ₀ (α x), p1tfiV C hEc h1 hAs δs h0s hmonos GB gF gZ U Γ α x)

/-- The encoding `enc(q, w) = enc(q, 0) + enc(0, w)`. -/
lemma p1tfi_enc_eq (q : ℂ × ℂ) (w : E2 × E2 × E2) :
    p1tsEnc (q, w) = p1tsEnc.toContinuousLinearMap.comp
        (ContinuousLinearMap.inl ℝ (ℂ × ℂ) (E2 × E2 × E2)) q +
      p1tsEnc.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ (ℂ × ℂ) (E2 × E2 × E2)) w := by
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply, ContinuousLinearEquiv.coe_coe, ← map_add, Prod.mk_add_mk,
    add_zero, zero_add]

variable {B : Set ℂ} {Bu : Set (ℂ × ℂ)}

/-- **The input is sc-smooth.** -/
theorem isScSmooth_p1tfiXm {α : EX 0 → (ScBanach.const (ℂ × ℂ)) 0} {O : Set (EX 0)}
    (hO : IsOpen O) (hα : IsScSmooth (F := ScBanach.const (ℂ × ℂ)) O α)
    (hBu : IsOpen Bu) (hαBu : MapsTo α O Bu)
    (hU : ∀ n, IsScFam n (ℂ × ℂ) (blocks As δs h0s hmonos)
      (blocks (p1nsCst E3 As) δs h0s hmonos) Bu U) :
    IsScSmooth (E := EX) (F := p1nsX 10 As δs h0s hmonos) O
      (p1tfiXm hAs δs h0s hmonos U α) := by
  have hOd : IsScDomain EX O := p1nfi_isScDomain hO
  have he1 : IsScSmooth (E := EX) (F := ScBanach.const (Fin 10 → ℝ)) O
      (ScOperator.ofConst (p1tsEnc.toContinuousLinearMap.comp
        (ContinuousLinearMap.inl ℝ (ℂ × ℂ) (E2 × E2 × E2))) 0 ∘ α) :=
    IsScSmooth.comp hOd (isScDomain_univ _)
      ((ScOperator.ofConst _).isScSmooth (isScDomain_univ _)) hα (mapsTo_univ _ _)
  have he2 : IsScSmooth (E := EX) (F := ScBanach.const (Fin 10 → ℝ)) O
      (((ScOperator.ofConst (p1tsEnc.toContinuousLinearMap.comp
        (ContinuousLinearMap.inr ℝ (ℂ × ℂ) (E2 × E2 × E2)))).comp
          (ScBanach.prodFstOp _ _)) 0) :=
    ScOperator.isScSmooth _ hOd
  have he := he1.add hOd he2
  have hNx : IsScSmooth (E := EX) (F := blocks As δs h0s hmonos) O
      (((ScBanach.IsScSubspace.inclOp (ncM_sectionsDense δs h0s hmonos As hAs)).comp
        ((ScBanach.IsScSubspace.inclOp (p1h0_isScSubspace hAs δs h0s hmonos)).comp
          (ScBanach.prodSndOp _ _))) 0) :=
    ScOperator.isScSmooth _ hOd
  have hUf : IsScSmooth (famDom (blocks As δs h0s hmonos) Bu) (famMap U) := fun n =>
    (hU n).isSck hBu
  have hUx := IsScSmooth.comp hOd (isScDomain_famDom hBu) hUf (hα.scPair hOd hNx)
    (fun x hx => hαBu hx)
  have hz : IsScSmooth (E := EX) (F := blocks (p1nsCst E3 As) δs h0s hmonos) O fun _ => 0 :=
    isScSmooth_const_of_mem_smooth hOd (zero_mem _)
  have hall := he.scPair hOd (hUx.scPair hOd (hz.scPair hOd hz))
  refine hall.congr hOd fun x _ => ?_
  change (_, _, _, _) = (p1tsEnc (α x, x.1), U (α x) 0 x.2.1.1, 0, 0)
  rw [p1tfi_enc_eq]
  rfl

include hEc in
/-- **The ambient map is sc-smooth** on an open set on which `α` is sc-smooth with values in the
parameter sets of the two families. -/
theorem isScSmooth_p1tfiFm {α : EX 0 → (ScBanach.const (ℂ × ℂ)) 0} {O : Set (EX 0)}
    (hO : IsOpen O) (hα : IsScSmooth (F := ScBanach.const (ℂ × ℂ)) O α)
    (hBu : IsOpen Bu) (hαBu : MapsTo α O Bu)
    (hU : ∀ n, IsScFam n (ℂ × ℂ) (blocks As δs h0s hmonos)
      (blocks (p1nsCst E3 As) δs h0s hmonos) Bu U)
    (hB : IsOpen B) (hαB : MapsTo (fun x => (α x).1) O B)
    (hΓ : P1nfiNeckRep (p1nb_isStdNeck C) C.δ C.h0 C.hmono As B Γ)
    (hΓf : ∀ n, IsScFam n ℂ (blocks (p1nsCst E2 As) δs h0s hmonos)
      (blocks (p1NAtlas (ntA2 C) (p1nb_isStdNeck C)) C.δ C.h0 C.hmono) B Γ) :
    IsScSmooth (E := EX) (F := ET) O
      (p1tfiFm C hEc h1 hAs δs h0s hmonos GB gF gZ U Γ κ₀ α) := by
  have hOd : IsScDomain EX O := p1nfi_isScDomain hO
  have hX := isScSmooth_p1tfiXm hAs δs h0s hmonos U hO hα hBu hαBu hU
  have hUniv : IsScDomain (p1nsX 10 As δs h0s hmonos) univ := isScDomain_univ _
  have hFar : IsScSmooth (E := EX) (F := ntEuSc C) O fun x =>
      p1tvFar C hEc h1 hAs δs h0s hmonos 0
        (p1nsF hAs GB δs h0s hmonos gF (p1tfiXm hAs δs h0s hmonos U α x)) := by
    have h2 := IsScSmooth.comp hOd hUniv (p1nsF_isScSmooth hAs GB δs h0s hmonos gF isOpen_univ)
      hX (mapsTo_univ _ _)
    exact IsScSmooth.comp hOd (isScDomain_univ _)
      ((p1tvFar C hEc h1 hAs δs h0s hmonos).isScSmooth (isScDomain_univ _)) h2
      (mapsTo_univ _ _)
  have hSB : IsScSmooth (E := EX) (F := blocks (p1nsCst E2 As) δs h0s hmonos) O fun x =>
      p1nsSB GB δs h0s hmonos gZ 0 (p1tfiXm hAs δs h0s hmonos U α x) :=
    IsScSmooth.comp hOd hUniv (p1nsSB_isScSmooth GB δs h0s hmonos gZ isOpen_univ) hX
      (mapsTo_univ _ _)
  have hα1 : IsScSmooth (E := EX) (F := ScBanach.const ℂ) O fun x => (α x).1 :=
    IsScSmooth.comp hOd (isScDomain_univ _)
      ((ScOperator.ofConst (ContinuousLinearMap.fst ℝ ℂ ℂ)).isScSmooth (isScDomain_univ _)) hα
      (mapsTo_univ _ _)
  have hNkf : IsScSmooth (famDom (blocks (p1nsCst E2 As) δs h0s hmonos) B)
      (famMap (p1tvNk C As Γ)) := fun n =>
    (isScFam_p1tvNk C hEc As hB hΓ hΓf n).isSck hB
  have hNk := IsScSmooth.comp hOd (isScDomain_famDom hB) hNkf (hα1.scPair hOd hSB)
    (fun x hx => hαB hx)
  have hPar : IsScSmooth (E := ScBanach.const (ℂ × ℂ))
      (F := ScBanach.const (ℂ × (Fin sphTree2.k → ℂ))) univ (p1tfiPar κ₀) := by
    refine isScSmooth_of_contDiffOn_const_finiteDim (isScDomain_univ _) ?_
    refine ContDiff.contDiffOn ?_
    exact (contDiff_snd.sub contDiff_const).prodMk (contDiff_pi.2 fun _ => contDiff_fst)
  have hPα : IsScSmooth (E := EX) (F := ScBanach.const (ℂ × (Fin sphTree2.k → ℂ))) O
      (p1tfiPar κ₀ ∘ α) :=
    IsScSmooth.comp hOd (isScDomain_univ _) hPar hα (mapsTo_univ _ _)
  exact hPα.scPair hOd (hFar.add hOd hNk)

end Amb

/-! ## The value of the ambient map at a chart point -/

section Pt

variable (C : NTChart sphTree2 ntCentre2) (hEc : P1TripEc C) (h1 : ∀ j, (ntA2 C).s0 j = 1)
  {As : SectionAtlas (E := E2) sphere3 ncMU} (hAs : DiscsInCharts As) (δs : ℕ → ℝ)
  (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs) (GB : GlueData (p1nsCst E3 As))
  (l : ℂ) (c p₀ : p1Conf3)
  {ρ : (ℂ × ℂ) × (E2 × E2 × E2) → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρs : tsupport ρ ⊆ p1tvLamU l p₀)
  {m : ℝ} (hm : 0 < m)
  (U : ℂ × ℂ → ScOperator (blocks As δs h0s hmonos) (blocks (p1nsCst E3 As) δs h0s hmonos))
  (Γ : ℂ → ScOperator (blocks (p1nsCst E2 As) δs h0s hmonos)
    (blocks (p1NAtlas (ntA2 C) (p1nb_isStdNeck C)) C.δ C.h0 C.hmono))

set_option quotPrecheck false in
local notation "EX" => (ScBanach.const (E2 × E2 × E2)).prod (p1H0 hAs δs h0s hmonos)
set_option quotPrecheck false in
local notation "gF" => p1tvCoef l c p₀ As hρ hρs hm (p1tvFv l c p₀) fun _ => p1tvFv_smooth
set_option quotPrecheck false in
local notation "gZ" => p1tvCoef l c p₀ As hρ hρs hm (p1tvZv l c p₀) fun _ => p1tvZv_smooth

/-- The hypotheses on the family `U` (the conclusion of `p1tse_exists_xiFam`). -/
def P1tfiXiRep (Bu : Set (ℂ × ℂ)) : Prop :=
  ∀ q ∈ Bu, ∀ (ξ : Section E2 sphere3) (v : (blocks As δs h0s hmonos) 0), IsRep (A := As) ξ v →
    IsRep (A := p1nsCst E3 As) (fun y => incD (p1tsThi l q.1 q.2 y) (ξ (p1tsThi l q.1 q.2 y)))
      (U q 0 v)

/-- **The vector `v(x)` at a chart point satisfying the hypotheses of the inverse**: with
`T' = T'_x`, `v(x) = Far(v_F) + v_N` (`p1neVec`) with `v_F` representing the far field of `T'`,
`v_N` satisfying `P1neNeck`, `T'` continuous with values in the domain of `ex_y⁻¹`. -/
theorem p1tfi_pt {B : Set ℂ} {Bu : Set (ℂ × ℂ)}
    (hΓ : P1nfiNeckRep (p1nb_isStdNeck C) C.δ C.h0 C.hmono As B Γ)
    (hUr : P1tfiXiRep δs h0s hmonos l U Bu)
    {α : EX 0 → (ScBanach.const (ℂ × ℂ)) 0} {x : EX 0} {a κ : ℂ} (hq : α x = (a, κ))
    (haΛ : (a, κ) ∈ p1tvΛ l) (haB : a ∈ B) (haU : (a, κ) ∈ Bu) (hρ1 : ρ ((a, κ), x.1) = 1)
    (hmar : ∀ y : S2, 2 * m ≤ p1tfiMg hAs δs h0s hmonos l c p₀ α x y)
    (hT0 : p1Mob (p1nsiCf p₀ x.1) (p1SmEx (p1H0Sec hAs δs h0s hmonos x.2.1)
      (p1tsThi l a κ (pt 0))) = p1Mob c (pt 0))
    (hT1 : p1Mob (p1nsiCf p₀ x.1) (p1SmEx (p1H0Sec hAs δs h0s hmonos x.2.1)
      (p1tsThi l a κ (pt 1))) = p1Mob c (pt 1)) :
    ∃ hv : p1neVec (p1nb_isStdNeck C) C.δ C.h0 C.hmono As δs h0s hmonos
        (p1nsSB GB δs h0s hmonos gF 0 (p1tfiXm hAs δs h0s hmonos U α x))
        (Γ a 0 (p1nsSB GB δs h0s hmonos gZ 0 (p1tfiXm hAs δs h0s hmonos U α x))) ∈
        p1NEu (p1nb_isStdNeck C) C.δ C.h0 C.hmono,
      (p1tfiV C hEc h1 hAs δs h0s hmonos GB gF gZ U Γ α x).1 =
        p1neVec (p1nb_isStdNeck C) C.δ C.h0 C.hmono As δs h0s hmonos
          (p1nsSB GB δs h0s hmonos gF 0 (p1tfiXm hAs δs h0s hmonos U α x))
          (Γ a 0 (p1nsSB GB δs h0s hmonos gZ 0 (p1tfiXm hAs δs h0s hmonos U α x))) ∧
      P1neNeck (p1nb_isStdNeck C) C.δ C.h0 C.hmono a
        (p1tvTg l c p₀ a κ x.1 (p1H0Sec hAs δs h0s hmonos x.2.1))
        (Γ a 0 (p1nsSB GB δs h0s hmonos gZ 0 (p1tfiXm hAs δs h0s hmonos U α x))) ∧
      IsRep (A := As)
        (p1neFarT (p1tvTg l c p₀ a κ x.1 (p1H0Sec hAs δs h0s hmonos x.2.1)))
        (p1nsSB GB δs h0s hmonos gF 0 (p1tfiXm hAs δs h0s hmonos U α x)) ∧
      Continuous (p1tvTg l c p₀ a κ x.1 (p1H0Sec hAs δs h0s hmonos x.2.1)) ∧
      (∀ y, p1tvTg l c p₀ a κ x.1 (p1H0Sec hAs δs h0s hmonos x.2.1) y ∈
        p1NLocImg y) := by
  set w := x.1
  set ξ := p1H0Sec hAs δs h0s hmonos x.2.1 with hξ_def
  set T := p1tvTg l c p₀ a κ w ξ with hT_def
  set X := p1tfiXm hAs δs h0s hmonos U α x with hX_def
  have haΛ' : a ∈ t4kΛ := haΛ.1
  obtain ⟨hξc, hξr⟩ := p1H0Sec_spec hAs δs h0s hmonos x.2.1
  have hXl : (X.1 : Fin 10 → ℝ) = p1tsEnc ((a, κ), w) := by
    change p1tsEnc (α x, x.1) = _
    rw [hq]
  have hX1 : IsRep (A := p1nsCst E3 As) (p1tvV l a κ ξ) X.2.1 := by
    have h := hUr (a, κ) haU ξ _ hξr
    change IsRep (A := p1nsCst E3 As) _ (U (α x) 0 x.2.1.1)
    rwa [hq]
  have hmar' : ∀ y : S2, 2 * m ≤ 1 + inner ℝ (p1lCen y) ((p1tvTg l c p₀ a κ w ξ y : S2) : E3) := by
    intro y
    have := hmar y
    unfold p1tfiMg at this
    rwa [hq] at this
  have hT : Continuous T :=
    continuous_p1tvTg l c p₀ a κ w ξ (p1nfi_continuous_exx hAs δs h0s hmonos _)
  have himg : ∀ y, T y ∈ p1NLocImg y := fun y h => by
    have := hmar' y
    change 1 + inner ℝ (p1lCen (y : E3)) ((T y : S2) : E3) = 0 at h
    rw [hT_def] at h
    linarith
  -- the far field
  have hvF : IsRep (A := As) (p1neFarT T) (p1nsSB GB δs h0s hmonos gF 0 X) :=
    p1tv_far_isRep l c p₀ GB hρ hρs hm haΛ hXl hX1 hρ1 hmar'
  have hFc : IsContSection (X := sphere3) ncMU (p1neFarT T) := fun y₀ =>
    p1ne_contAt_far hT.continuousAt (himg y₀)
  have hmemF : p1nsSB GB δs h0s hmonos gF 0 X ∈ sectionSpace As δs h0s hmonos :=
    p1nfi_mem_secSpaceT As hFc hvF
  have hFx : (p1nsF hAs GB δs h0s hmonos gF X).1 = p1nsSB GB δs h0s hmonos gF 0 X :=
    p1nsF_coe_of_mem hAs GB δs h0s hmonos gF hmemF
  have hT0' : T (pt 0) = pt 0 := p1tvTg_pt l c p₀ a κ w ξ 0 hT0
  have hT1' : T (pt 1) = pt 1 := p1tvTg_pt l c p₀ a κ w ξ 1 hT1
  have hsec : p1H0Sec hAs δs h0s hmonos (p1nsF hAs GB δs h0s hmonos gF X) = p1neFarT T :=
    p1H0Sec_eq hAs δs h0s hmonos hFc (by rw [hFx]; exact hvF)
  have hF0 : p1H0Sec hAs δs h0s hmonos (p1nsF hAs GB δs h0s hmonos gF X) (pt 0) = 0 := by
    rw [hsec, p1neFarT, hT0', p1NLocInv_self, smul_zero]
  have hF1 : p1H0Sec hAs δs h0s hmonos (p1nsF hAs GB δs h0s hmonos gF X) (pt 1) = 0 := by
    rw [hsec, p1neFarT, hT1', p1NLocInv_self, smul_zero]
  -- the neck field
  have hZr : IsRep (A := p1nsCst E2 As) (p1neZtT a T) (p1nsSB GB δs h0s hmonos gZ 0 X) :=
    p1tv_neck_isRep l c p₀ GB hρ hρs hm haΛ hXl hX1 hρ1 hmar'
  have hZc : Continuous (p1neZtT a T) := continuous_p1neZtT haΛ'.1 hT himg
  have hN : P1neNeck (p1nb_isStdNeck C) C.δ C.h0 C.hmono a T
      (Γ a 0 (p1nsSB GB δs h0s hmonos gZ 0 X)) :=
    p1neNeck_of_fam _ _ _ _ (hΓ a haB _ _ hZr hZc)
  have hv := p1ne_mem_Eu h1 hT himg hT1' hvF hN
  refine ⟨hv, ?_, hN, hvF, hT, himg⟩
  change (p1tvFar C hEc h1 hAs δs h0s hmonos 0 (p1nsF hAs GB δs h0s hmonos gF X)).1 +
    (p1tvNk C As Γ (α x).1 0 (p1nsSB GB δs h0s hmonos gZ 0 X)).1 = _
  rw [p1tvFar_coe C hEc h1 hAs δs h0s hmonos hF0 hF1, hFx, hq,
    p1tvNk_coe C hEc As hΓ haB hZc hZr]
  rfl

end Pt

end GWMemoir
