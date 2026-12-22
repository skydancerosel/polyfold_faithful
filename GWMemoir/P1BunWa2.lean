import GWMemoir.P1BunWa1
import GWMemoir.P1BunX18

/-!
# The fibre maps across a node over a general parameter space

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the hat gluing,
Theorem 2.50, pp. 49–52), Theorem 2.57 (pp. 57–58) and Theorem 5.1 (pp. 135–147).

Let `S` be a space of parameters `q` with a gluing parameter `a(q)` and a section `x(q)` of the
source over the atlas `A`, a gluing parameter `a'(q)` and a section `x'(q)` of the target over the
atlas `B`, and pairs `(D, C)` of domain maps depending on finitely many parameters `κ(q)`.
Where the glued maps correspond under `(D, C)` and a change `g` of the target there is, near a
point with `a = 0`, a family of fibre maps, sc-smooth with its `[1]`-part across `a = 0`, which transports the
filled forms.  In `GWMemoir.P1BunX18` the space `S` is the space of the pairs `(a, x)`; here it may
have further parameters.

* `p1bwt_GaP_ae`, `p1bwt_GaM_ae`, **`p1bwt_exists_neckPart`**: the neck part;
* `P1bwtTr`: the data; `P1bwtTr.fixD`, `P1bwtTr.fixC`, `P1bwtTr.exists_reg`, `P1bwtTr.mix`;
* **`p1bwt_exists`**: the fibre maps, with the relation `GWMemoir.P1bxGoal`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck GWMemoir.Comp51 MeasureTheory

noncomputable section

namespace GWMemoir

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)
local notation "NN" => Fin (Module.finrank ℝ E2)
local notation "S2D" => Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞

/-! ## 1. The neck part -/

section Neck

variable (C : NTChart sphTree2 ntCentre2) (hC1 : ∀ o, C.A.s0 o = 1)
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (hD : P1NDense hA C.δ C.h0 C.hmono) (hs1 : ∀ j, A.s0 j = 1)
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

set_option hygiene false in
local notation "EA" => p1NEuSc hA C.δ C.h0 C.hmono hD
set_option hygiene false in
local notation "ηA" => p1NEta hA C.δ C.h0 C.hmono hD
set_option hygiene false in
local notation "repC" => IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
set_option hygiene false in
local notation "rep0" => IsFormRep (A := p1bvA0 C) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
set_option hygiene false in
local notation "v2" => valCLM (2 + 0) (δ_nonneg C.δ C.h0 C.hmono 0)
set_option hygiene false in
local notation "ξs" => p1bxXs C.δ C.h0 C.hmono hA hD
set_option hygiene false in
local notation "Us" => p1bxUo C.δ C.h0 C.hmono (p1bvA0 C) 0
set_option hygiene false in
local notation "N1" => p1bxN1 C.δ C.h0 C.hmono (Module.finrank ℝ E2)

section Ae

variable {Q : Type} {G : Set Q} {κ : Q → P} {a a' : Q → ℂ} {x : Q → (EA) 0} {D Cm : Q → S2D}
  {B : Set P} {N : ℕ} {h₁ : ℝ} {Ψp Ψm : P × (ℝ × ℝ) → ℝ × ℝ}
  (H : P1bxNeck G κ a a' D Cm B N h₁ Ψp Ψm)
  {b₀ : (p1ndtD2 C.δ C.h0 C.hmono) 0} (hb₀ : P1bxBg C.δ C.h0 C.hmono b₀)
  {g : HolAutS2} {O : Set E2} {Ge : E2 → E2} (Tg : P1bxTg g.φ O Ge) {S₀ S : ℝ}
  (hS₀ : 1 ≤ S₀) (hS : S₀ + 1 + h₁ + N ≤ S)

include H in
/-- The neck data at one parameter `q`, as data over the pair `(a(q), x(q))`. -/
lemma p1bwt_neck_pt (x : Q → (EA) 0) {q : Q} (hq : q ∈ G) :
    P1bxNeck ({(a q, x q)} : Set ((parDom ℂ EA) 0)) (fun _ => κ q)
      (fun p : (parDom ℂ EA) 0 => p.1) (fun _ => a' q) (fun _ => D q) (fun _ => Cm q) B N h₁ Ψp
      Ψm := by
  have e : ∀ p : (parDom ℂ EA) 0, p ∈ ({(a q, x q)} : Set ((parDom ℂ EA) 0)) → p.1 = a q :=
    fun p hp => congrArg Prod.fst (mem_singleton_iff.1 hp)
  exact {
    one_le := H.one_le
    maps := fun _ _ => H.maps hq
    mapP := H.mapP
    mapM := H.mapM
    dispP := H.dispP
    dispM := H.dispM
    lt_half := fun p hp => by rw [e p hp]; exact H.lt_half q hq
    lt_half' := fun _ _ => H.lt_half' q hq
    zero_iff := fun p hp => by rw [e p hp]; exact H.zero_iff q hq
    len := fun p hp => by rw [e p hp]; exact H.len q hq
    main := fun p hp => by rw [e p hp]; exact H.main q hq
    ghost := fun p hp => by rw [e p hp]; exact H.ghost q hq }

include hC1 hs1 H hb₀ Tg hS₀ hS

/-- **The reading of `Γ(gE⁺) dg W⁺` on the first neck.** -/
theorem p1bwt_GaP_ae {q : Q} (hq : q ∈ G) (hsm : P1bxSmN C.δ C.h0 C.hmono hA hD (x q))
    (hreg : P1bxReg O S₀ (a q) (ηA (x q)))
    (hbig : a q ≠ 0 → 4 * N + 2 + 2 * S₀ ≤ glLength (a q)) {F : Form E2 twoSpheres}
    (hF : IsAntiOff jStd sphTree2.X ntCentre2.fold (F : Form E2 sphTree2.X))
    {w : (fibreBlocks (p1bvA0 C) C.δ C.h0 C.hmono) 0} (hw : rep0 (p1bvQf F) w) :
    ∀ᵐ y ∂cyl, zyPS (y.1 + h₁ + 1, y.2) ∈ p1bxWp (a' q) → S < y.1 + h₁ + 1 → ∀ i : NN,
      crd i (p1bxGaP g (D q) (a q) (ηA (x q)) F (zyPS (y.1 + h₁ + 1, y.2))
        (zyDS (y.1 + h₁ + 1, y.2))) =
        (v2 (p1bxNP (2 * N + 1) isCutoff_stdCutoff C.δ C.h0 C.hmono (contDiff_p1bxFc Tg.smooth) Ψp
          (a q) (κ q) (ξs b₀ (x q)) (Us w) i) : ℝ × ℝ → ℝ) y :=
  p1bx14_GaP_ae C hC1 hA hD hs1 (p1bwt_neck_pt C hA hD H x hq) hb₀ Tg hS₀ hS (mem_singleton _)
    hsm hreg hbig hF hw

/-- **The reading of `Γ(gE⁻) dg W⁻` on the second neck.** -/
theorem p1bwt_GaM_ae {q : Q} (hq : q ∈ G) (hsm : P1bxSmN C.δ C.h0 C.hmono hA hD (x q))
    (hreg : P1bxReg O S₀ (a q) (ηA (x q)))
    (hbig : a q ≠ 0 → 4 * N + 2 + 2 * S₀ ≤ glLength (a q)) {F : Form E2 twoSpheres}
    (hF : IsAntiOff jStd sphTree2.X ntCentre2.fold (F : Form E2 sphTree2.X))
    {w : (fibreBlocks (p1bvA0 C) C.δ C.h0 C.hmono) 0} (hw : rep0 (p1bvQf F) w) :
    ∀ᵐ y ∂cyl, zyPS (h₁ - y.1 + 1, -y.2) ∈ p1bxWm (a' q) → S < h₁ - y.1 + 1 → ∀ i : NN,
      crd i (p1bxGaM g (Cm q) (a q) (ηA (x q)) F (zyPS (h₁ - y.1 + 1, -y.2))
        (zyDS (h₁ - y.1 + 1, -y.2))) =
        -(v2 (p1bxNM (2 * N + 1) isCutoff_stdCutoff C.δ C.h0 C.hmono (contDiff_p1bxFc Tg.smooth) Ψm
          (a q) (κ q) (ξs b₀ (x q)) (Us w) i) : ℝ × ℝ → ℝ) y :=
  p1bx14_GaM_ae C hC1 hA hD hs1 (p1bwt_neck_pt C hA hD H x hq) hb₀ Tg hS₀ hS (mem_singleton _)
    hsm hreg hbig hF hw

end Ae

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {W : ScBanach}

set_option hygiene false in
local notation "SS" => (parDom V W) 0

/-- The node pair is an sc-smooth map. -/
theorem p1bwt_isScSmooth_Xs {b₀ : (p1ndtD2 C.δ C.h0 C.hmono) 0}
    (hb : b₀ ∈ (p1ndtD2 C.δ C.h0 C.hmono).smooth) {G : Set SS} (hG : IsOpen G) {x : SS → (EA) 0}
    (hx : IsScSmooth (E := parDom V W) (F := EA) G x) :
    IsScSmooth (E := parDom V W) (F := p1bxPr C.δ C.h0 C.hmono 2) G fun q => ξs b₀ (x q) := by
  have hGd : IsScDomain (parDom V W) G := (relOpen_of_isOpen hG).isScDomain
  have h1 : IsScSmooth (E := parDom V W) (F := p1ndtD2 C.δ C.h0 C.hmono) G
      fun q => p1nexNB C.δ C.h0 C.hmono 0 (x q).1 := by
    have h := IsScSmooth.comp hGd (isScDomain_univ _)
      ((p1bxNBo C hA hD).isScSmooth (isScDomain_univ _)) hx fun _ _ => mem_univ _
    exact h
  have hc : IsScSmooth (E := parDom V W) (F := p1ndtD2 C.δ C.h0 C.hmono) G fun _ => b₀ := by
    refine IsScSmooth.of_contDiffOn_levels hGd
      (fun m _ _ => (p1ndtD2 C.δ C.h0 C.hmono).mem_smooth_iff.1 hb m) fun m => ?_
    obtain ⟨y, hy⟩ := (p1ndtD2 C.δ C.h0 C.hmono).mem_smooth_iff.1 hb m
    exact contDiffOn_const.congr fun z _ => levelMap_eq_of_toBase_eq hy
  exact (((p1bxRe C.δ C.h0 C.hmono).isScSmooth (isScDomain_univ _)).comp hGd (isScDomain_univ _)
    (h1.add hGd hc) fun _ _ => mem_univ _)

variable {G : Set SS} {κ : SS → P} {a a' : SS → ℂ} {x : SS → (EA) 0} {D Cm : SS → S2D} {B : Set P}
  {N : ℕ} {h₁ : ℝ} {Ψp Ψm : P × (ℝ × ℝ) → ℝ × ℝ} (H : P1bxNeck G κ a a' D Cm B N h₁ Ψp Ψm)
  {b₀ : (p1ndtD2 C.δ C.h0 C.hmono) 0} (hb₀ : P1bxBg C.δ C.h0 C.hmono b₀)
  {g : HolAutS2} {O : Set E2} {Ge : E2 → E2} (Tg : P1bxTg g.φ O Ge) {S₀ S : ℝ}
  (hS₀ : 1 ≤ S₀) (hS : S₀ + 1 + h₁ + N ≤ S)

include hC1 hs1 H hb₀ Tg hS₀ hS

/-- **The neck part.** -/
theorem p1bwt_exists_neckPart (hG : IsOpen G)
    (ha : IsScSmooth (E := parDom V W) (F := ScBanach.const ℂ) G a)
    (hx : IsScSmooth (E := parDom V W) (F := EA) G x) (hbs : b₀ ∈ (p1ndtD2 C.δ C.h0 C.hmono).smooth)
    (hκ : IsScSmooth (E := parDom V W) (F := ScBanach.const P) G κ)
    (hdisc : P1bx9Disc (p1bvA0 C) S)
    (hsm : ∀ q ∈ G, P1bxSmN C.δ C.h0 C.hmono hA hD (x q))
    (hreg : ∀ q ∈ G, P1bxReg O S₀ (a q) (ηA (x q)))
    (hbig : ∀ q ∈ G, a q ≠ 0 → 4 * N + 2 + 2 * S₀ ≤ glLength (a q))
    (hDh : ∀ q ∈ G, ∀ y : S2, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (D q) y).comp (jStdMap y) =
      (jStdMap (D q y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (D q) y))
    (hCh : ∀ q ∈ G, ∀ y : S2, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Cm q) y).comp (jStdMap y) =
      (jStdMap (Cm q y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Cm q) y)) :
    ∃ T : SS → (ntFib C) 0 →L[ℝ] (ntFib C) 0,
      P1BvFib (V := V) (W := W) (X := ntFib C) (Y := ntFib C) G T ∧
      ∀ q ∈ G, ∀ (F : Form E2 twoSpheres) (w : (ntFib C) 0),
        IsAntiOff jStd sphTree2.X ntCentre2.fold (F : Form E2 sphTree2.X) →
        repC (F : Form E2 sphTree2.X) w.1 → ∃ ν : Form E2 twoSpheres,
          IsAntiOff p1bvJ0 twoSpheres (fun _ => (0 : E2)) ν ∧
          repC (p1bvUf ν : Form E2 sphTree2.X) (T q w).1 ∧
          (∀ z ∈ p1bxWp (a' q), ν (Sum.inl z) = p1bxTh S z • p1bxGaP g (D q) (a q) (ηA (x q)) F z) ∧
          ∀ z ∈ p1bxWm (a' q), ν (Sum.inr z) =
            p1bxTh S z • p1bxGaM g (Cm q) (a q) (ηA (x q)) F z := by
  classical
  have hS1 : 1 ≤ S := by have := H.one_le; have : (0 : ℝ) ≤ N := Nat.cast_nonneg N; linarith
  have hS2 : 2 ≤ S := by have := H.one_le; have : (0 : ℝ) ≤ N := Nat.cast_nonneg N; linarith
  obtain ⟨Dn, hDn⟩ := p1bv_exists_dn C
  obtain ⟨Up, hUp⟩ := p1bv_exists_up C
  have hGd : IsScDomain (parDom V W) G := (relOpen_of_isOpen hG).isScDomain
  have hξ := p1bwt_isScSmooth_Xs C hA hD hbs hG hx
  have hF := contDiff_p1bxFc Tg.smooth
  let Em := scCodRestrict (p1bv_cst_dense C) (p1bxEm C.δ C.h0 C.hmono S h₁ (p1bvA0 C))
    (p1bx15_Em_mem C hdisc hS2 hC1 h₁)
  let NP : SS → (p1bxNk C.δ C.h0 C.hmono (Module.finrank ℝ E2)) 0 →L[ℝ] (N1) 0 := fun q =>
    p1bxNP (2 * N + 1) isCutoff_stdCutoff C.δ C.h0 C.hmono hF Ψp (a q) (κ q) (ξs b₀ (x q))
  let NM : SS → (p1bxNk C.δ C.h0 C.hmono (Module.finrank ℝ E2)) 0 →L[ℝ] (N1) 0 := fun q =>
    p1bxNM (2 * N + 1) isCutoff_stdCutoff C.δ C.h0 C.hmono hF Ψm (a q) (κ q) (ξs b₀ (x q))
  have hNP : P1BvFib (V := V) (W := W) G NP :=
    p1bxNP_fib (2 * N + 1) isCutoff_stdCutoff C.δ C.h0 C.hmono hF hG H.mapP ha H.lt_half hκ
      H.maps hξ
  have hNM : P1BvFib (V := V) (W := W) G NM :=
    p1bxNM_fib (2 * N + 1) isCutoff_stdCutoff C.δ C.h0 C.hmono hF hG H.mapM ha H.lt_half hκ
      H.maps hξ
  let Pm : SS → (p1bxNk C.δ C.h0 C.hmono (Module.finrank ℝ E2)) 0 →L[ℝ] ((N1).prod (N1)) 0 :=
    fun q => ((inlSc (N1) (N1)) 0).comp (NP q) + ((inrSc (N1) (N1)) 0).comp (NM q)
  have hPm : P1BvFib (V := V) (W := W) G Pm :=
    ((P1BvFib.op hG (inlSc (N1) (N1))).comp hG hNP).add hG
      ((P1BvFib.op hG (inrSc (N1) (N1))).comp hG hNM)
  let Ed := (p1bxUo C.δ C.h0 C.hmono (p1bvA0 C)).comp Dn
  refine ⟨fun q => ((Up.comp Em) 0).comp ((Pm q).comp (Ed 0)),
    (P1BvFib.op hG (Up.comp Em)).comp hG (hPm.comp hG (P1BvFib.op hG Ed)), ?_⟩
  intro q hq F w hFa hr
  have hw := hDn F w hr
  set u := Us (Dn 0 w) with hu
  set om : ((N1).prod (N1)) 0 := (NP q u, NM q u) with hom
  have hPu : Pm q u = om := by
    refine Prod.ext ?_ ?_
    · exact add_zero (NP q u)
    · exact zero_add (NM q u)
  set γp := p1bxGaP g (D q) (a q) (ηA (x q)) F with hγp
  set γm := p1bxGaM g (Cm q) (a q) (ηA (x q)) F with hγm
  have a1 := p1bwt_GaP_ae C hC1 hA hD hs1 H hb₀ Tg hS₀ hS hq (hsm q hq) (hreg q hq) (hbig q hq)
    hFa hw
  have a2 := p1bwt_GaM_ae C hC1 hA hD hs1 H hb₀ Tg hS₀ hS hq (hsm q hq) (hreg q hq) (hbig q hq)
    hFa hw
  obtain ⟨ν, n1, n2, n3, n4⟩ := p1bxEm_exists C.δ C.h0 C.hmono h₁ (p1bvA0_std C) hC1 hdisc hS2 om
    (p1bxWp (a' q) \ {pt 2}) (p1bxWm (a' q) \ {pt 2}) γp γm (fun z hz h => by
      obtain ⟨p, rfl, hp⟩ := p1bx15_point hS1 hz.2 h
      exact p1bx15_GaP_anti H Tg hS₀ hS hq (hreg q hq) (hbig q hq) hFa (hDh q hq) hp hz.1)
    (fun z hz h => by
      obtain ⟨p, rfl, hp⟩ := p1bx15_point hS1 hz.2 h
      exact p1bx15_GaM_anti H Tg hS₀ hS hq (hreg q hq) (hbig q hq) hFa (hCh q hq) hp hz.1)
    (by
      filter_upwards [(Neck.measurePreserving_shT (1 + h₁) 0).quasiMeasurePreserving.ae a1]
        with p h1 hW hp k
      have e : ((Neck.shT (1 + h₁) 0 p).1 + h₁ + 1, (Neck.shT (1 + h₁) 0 p).2) =
          (p.1, Neck.rot 0 p.2) :=
        Prod.ext (by change p.1 - (1 + h₁) + h₁ + 1 = p.1; ring) rfl
      rw [e] at h1
      rw [p1bx11_PS_rot, p1bx11_DS_rot, sub_zero] at h1
      exact h1 hW.1 (by change S < p.1 - (1 + h₁) + h₁ + 1; linarith) k)
    (by
      filter_upwards [(measurePreserving_rfT (1 + h₁) 0).quasiMeasurePreserving.ae a2]
        with p h1 hW hp k
      obtain ⟨m, hm⟩ := Neck.rot_int p.2 0
      have e : (h₁ - (rfT (1 + h₁) 0 p).1 + 1, -(rfT (1 + h₁) 0 p).2) =
          (p.1, p.2 + ((-m : ℤ) : ℝ)) :=
        Prod.ext (by change h₁ - (1 + h₁ - p.1) + 1 = p.1; ring)
          (by change -(Neck.rot p.2 0) = _; rw [hm]; push_cast; ring)
      rw [e] at h1
      rw [zyPS_add_int, zyDS_add_int] at h1
      exact h1 hW.1 (by change S < h₁ - (1 + h₁ - p.1) + 1; linarith) k)
  let ν' : Form E2 twoSpheres := fun x => match x with
    | Sum.inl z => if z = pt 2 then p1bxTh S z • γp z else ν (Sum.inl z)
    | Sum.inr z => if z = pt 2 then p1bxTh S z • γm z else ν (Sum.inr z)
  have l1 : ∀ z : S2, z ≠ pt 2 → ν' (Sum.inl z) = ν (Sum.inl z) := fun z hz => if_neg hz
  have l2 : ∀ z : S2, z ≠ pt 2 → ν' (Sum.inr z) = ν (Sum.inr z) := fun z hz => if_neg hz
  refine ⟨ν', ?_, ?_, fun z hz => ?_, fun z hz => ?_⟩
  · intro x hx
    obtain ⟨h1, h2⟩ := p1bx15_isOff hx
    have e : ν' x = ν x := by
      rcases x with z | z
      · exact l1 z fun h => h1 (congrArg Sum.inl h)
      · exact l2 z fun h => h2 (congrArg Sum.inr h)
    rw [e]
    exact n1 x hx
  · refine hUp ν' _ ?_
    have e : (Em 0 (Pm q (Ed 0 w))).1 = p1bxEm C.δ C.h0 C.hmono S h₁ (p1bvA0 C) 0 om :=
      congrArg (p1bxEm C.δ C.h0 C.hmono S h₁ (p1bvA0 C) 0) hPu
    refine p1bx13_modify (p1bvA0_std C) hdisc (ν := ν) ?_ l1 l2
    exact e ▸ n2
  · by_cases h : z = pt 2
    · exact if_pos h
    · exact (l1 z h).trans (n3 z ⟨hz, h⟩)
  · by_cases h : z = pt 2
    · exact if_pos h
    · exact (l2 z h).trans (n4 z ⟨hz, h⟩)

end Neck

/-! ## 2. The data -/

section Tr

lemma p1bwt_tendsto (ε a t : ℝ) (hε : ε = 1) :
    Tendsto (fun s : ℝ => zyPS (ε * s + a, t)) atTop (𝓝 (pt 2 : S2)) := by
  subst hε
  have h1 : Tendsto (fun s : ℝ => expPolar (1 * s + a, t)) atTop (𝓝 (0 : ℂ)) := by
    refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    have e : ∀ s : ℝ, ‖expPolar (1 * s + a, t)‖ = Real.exp (-2 * Real.pi * (1 * s + a)) := fun s =>
      norm_expPolar _
    simp only [e]
    refine Real.tendsto_exp_atBot.comp ?_
    refine Tendsto.const_mul_atTop_of_neg (by linarith [Real.pi_pos]) ?_
    exact tendsto_atTop_add_const_right _ _ (tendsto_id.congr fun s => (one_mul s).symm)
  have h2 : ContinuousAt nodeU_chart.symm (0 : ℂ) := by
    have := (nodeU_chart.continuousAt_symm (x := (0 : ℂ)) (by
      rw [← p1cd_chi_pt2]
      exact nodeU_chart.map_source ((nodeSa_mem_chi_source_iff _).2 (pt_ne_neg 2))))
    exact this
  have h3 := h2.tendsto.comp h1
  have e : nodeU_chart.symm (0 : ℂ) = (pt 2 : S2) := by
    rw [← p1cd_chi_pt2]
    exact nodeU_chart.left_inv ((nodeSa_mem_chi_source_iff _).2 (pt_ne_neg 2))
  rw [e] at h3
  exact h3

variable (C : NTChart sphTree2 ntCentre2)
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (hD : P1NDense hA C.δ C.h0 C.hmono)
  {Bt : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hB : IsStdNeck Bt)
  (hDB : P1NDense hB C.δ C.h0 C.hmono)
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {W : ScBanach}
  {P Pn : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Pn] [NormedSpace ℝ Pn] [FiniteDimensional ℝ Pn]

set_option hygiene false in
local notation "EA" => p1NEuSc hA C.δ C.h0 C.hmono hD
set_option hygiene false in
local notation "ηA" => p1NEta hA C.δ C.h0 C.hmono hD
set_option hygiene false in
local notation "EB" => p1NEuSc hB C.δ C.h0 C.hmono hDB
set_option hygiene false in
local notation "ηB" => p1NEta hB C.δ C.h0 C.hmono hDB
set_option hygiene false in
local notation "SS" => (parDom V W) 0

/-- **A family of domain maps `(D, C)`** with neck data over `G`, for the change `g` of the target:
`a`, `x` are the gluing parameter and the section of the source, `a'`, `x'` those of the target. -/
structure P1bwtTr (G : Set SS) (a a' : SS → ℂ) (x : SS → (EA) 0) (x' : SS → (EB) 0) (g : HolAutS2)
    (Λ : Set P) (Dm Cm : P → S2D) (Nd Nc : P × S2 → S2) (κf : SS → P) (κn : SS → Pn)
    (B : Set Pn) (N : ℕ) (h₁ : ℝ)
    (Ψp Ψm : Pn × (ℝ × ℝ) → ℝ × ℝ) : Prop where
  isOpen : IsOpen G
  a_smooth : IsScSmooth (E := parDom V W) (F := ScBanach.const ℂ) G a
  a'_smooth : IsScSmooth (E := parDom V W) (F := ScBanach.const ℂ) G a'
  smooth : IsScSmooth (E := parDom V W) (F := EA) G x
  smooth' : IsScSmooth (E := parDom V W) (F := EB) G x'
  neck : P1bxNeck G κn a a' (fun q => Dm (κf q))
    (fun q => Cm (κf q)) B N h₁ Ψp Ψm
  κn_smooth : IsScSmooth (E := parDom V W) (F := ScBanach.const Pn) G κn
  κf_smooth : IsScSmooth (E := parDom V W) (F := ScBanach.const P) G κf
  Λ_open : IsOpen Λ
  maps : MapsTo κf G Λ
  Nd_smooth : ∀ κ ∈ Λ, ∀ y, ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ Nd (κ, y)
  Nc_smooth : ∀ κ ∈ Λ, ∀ y, ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ Nc (κ, y)
  Nd_eq : ∀ κ ∈ Λ, ∀ y, Dm κ y = Nd (κ, y)
  Nc_eq : ∀ κ ∈ Λ, ∀ y, Cm κ y = Nc (κ, y)
  holD : ∀ κ ∈ Λ, ∀ y : S2, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Dm κ) y).comp (jStdMap y) =
    (jStdMap (Dm κ y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Dm κ) y)
  holC : ∀ κ ∈ Λ, ∀ y : S2, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Cm κ) y).comp (jStdMap y) =
    (jStdMap (Cm κ y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Cm κ) y)
  relP : ∀ q ∈ G, ∀ z ∈ p1bxWp (a' q),
    p1bxMP (a' q) (ηB (x' q)) z = g.φ (p1bxMP (a q) (ηA (x q)) (Dm (κf q) z))
  relM : ∀ q ∈ G, ∀ w ∈ p1bxWm (a' q),
    p1bxMM (a' q) (ηB (x' q)) w = g.φ (p1bxMM (a q) (ηA (x q)) (Cm (κf q) w))
  conj : ∀ q ∈ G, a q ≠ 0 → ∀ w, Cm (κf q) w = t4kI (a q) (Dm (κf q) (t4kI (a' q) w))

variable {C hA hD hB hDB} {G : Set SS} {a a' : SS → ℂ} {x : SS → (EA) 0} {x' : SS → (EB) 0}
  {g : HolAutS2} {Λ : Set P} {Dm Cm : P → S2D}
  {Nd Nc : P × S2 → S2} {κf : SS → P} {κn : SS → Pn} {B : Set Pn} {N : ℕ} {h₁ : ℝ}
  {Ψp Ψm : Pn × (ℝ × ℝ) → ℝ × ℝ}
  (H : P1bwtTr C hA hD hB hDB G a a' x x' g Λ Dm Cm Nd Nc κf κn B N h₁ Ψp Ψm)

include H

lemma P1bwtTr.zero {q : SS} (hq : q ∈ G) (h : (a q) = 0) : (a' q) = 0 := (H.neck.zero_iff q hq).2 h

/-- Over a map with a node `D` fixes `e₂`. -/
theorem P1bwtTr.fixD {q : SS} (hq : q ∈ G) (h : (a q) = 0) : Dm (κf q) (pt 2) = pt 2 := by
  refine p1bx17_eq_pt2 fun S => ?_
  have h1 := p1bwt_tendsto 1 (h₁ + 1) 0 rfl
  have h2 : Tendsto (fun s : ℝ => p1nsHt (Dm (κf q) (zyPS (1 * s + (h₁ + 1), 0)))) atTop
      (𝓝 (p1nsHt (Dm (κf q) (pt 2)))) :=
    ((p1bx17_cont.comp (Dm (κf q)).continuous).tendsto _).comp h1
  refine ge_of_tendsto h2 ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (S + N)] with s hs hs'
  have e := H.neck.main q hq s 0 hs (Or.inl h)
  have e2 : ((1 * s + (h₁ + 1), 0) : ℝ × ℝ) = (s + h₁ + 1, 0) := Prod.ext (by
    change 1 * s + (h₁ + 1) = s + h₁ + 1; ring) rfl
  rw [e2]
  change p1nnHs S ≤ p1nsHt (Dm (κf q) _)
  rw [show Dm (κf q) (zyPS (s + h₁ + 1, 0)) = _ from e, p1bx17_ht_PS]
  refine p1nnHs_mono' ?_
  have := abs_le.1 (H.neck.dispP _ (H.neck.maps hq) (s, 0))
  change S ≤ (Ψp (κn q, (s, 0))).1 + 1
  linarith [this.1]

/-- Over a map with a node `C` fixes `e₂`. -/
theorem P1bwtTr.fixC {q : SS} (hq : q ∈ G) (h : (a q) = 0) : Cm (κf q) (pt 2) = pt 2 := by
  refine p1bx17_eq_pt2 fun S => ?_
  have h1 := p1bwt_tendsto 1 (h₁ + 1) 0 rfl
  have h2 : Tendsto (fun s : ℝ => p1nsHt (Cm (κf q) (zyPS (1 * s + (h₁ + 1), 0)))) atTop
      (𝓝 (p1nsHt (Cm (κf q) (pt 2)))) :=
    ((p1bx17_cont.comp (Cm (κf q)).continuous).tendsto _).comp h1
  refine ge_of_tendsto h2 ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (S + N)] with s hs hs'
  have e := H.neck.ghost q hq (-s) 0 (by linarith) (Or.inl h)
  have e2 : ((1 * s + (h₁ + 1), 0) : ℝ × ℝ) = (h₁ - -s + 1, -0) := Prod.ext (by
    change 1 * s + (h₁ + 1) = h₁ - -s + 1; ring) (by change (0 : ℝ) = -0; simp)
  rw [e2]
  change p1nnHs S ≤ p1nsHt (Cm (κf q) _)
  rw [show Cm (κf q) (zyPS (h₁ - -s + 1, -0)) = _ from e, p1bx17_ht_PS]
  refine p1nnHs_mono' ?_
  have := abs_le.1 (H.neck.dispM _ (H.neck.maps hq) (-s, 0))
  change S ≤ 1 - (Ψm (κn q, (-s, 0))).1
  have h3 : (Ψm (κn q, (-s, 0))).1 - -s ≤ N := this.2
  linarith

/-- **The readings on the necks lie in a set where `g` is given in the chart at `e₂`.** -/
theorem P1bwtTr.exists_reg (hs0 : ∀ j, 1 ≤ A.s0 j) {u₀ : SS} (hu₀ : u₀ ∈ G) (h0 : (a u₀) = 0) :
    ∃ (O : Set E2) (Ge : E2 → E2) (S₀ : ℝ), P1bxTg g.φ O Ge ∧ 1 ≤ S₀ ∧ ∀ᶠ x in 𝓝 (x u₀),
      P1bxSmN C.δ C.h0 C.hmono hA hD x → ∀ a : ℂ, ‖a‖ < 1 / 2 → P1bxReg O S₀ a (ηA x) := by
  have h0' := H.zero hu₀ h0
  obtain ⟨hc₀, -, -, -⟩ := p1NEta_spec hA C.δ C.h0 C.hmono hD (x u₀)
  have hfr : Continuous fun y : S2 => φp (p1NPre p1NLoc (ηA (x u₀)) (Sum.inr y)) :=
    (continuousOn_extChartAt (I := 𝓘(ℝ, E2)) (pt 2 : S2)).comp_continuous
      ((p1ng1_continuous_pre hc₀).comp continuous_inr) fun y => p1ng1_inr_source _ y
  have hK : IsCompact (range fun y : S2 => φp (p1NPre p1NLoc (ηA (x u₀)) (Sum.inr y))) :=
    isCompact_range hfr
  have hKs : ∀ v ∈ range fun y : S2 => φp (p1NPre p1NLoc (ηA (x u₀)) (Sum.inr y)),
      g.φ ((φp).symm v) ∈ (φp).source := by
    rintro _ ⟨y, rfl⟩
    obtain ⟨w, rfl⟩ := (Cm (κf u₀)).surjective y
    have h1 : (φp).symm (φp (p1NPre p1NLoc (ηA (x u₀)) (Sum.inr (Cm (κf u₀) w)))) = _ :=
      (φp).left_inv (p1ng1_inr_source _ _)
    have h2 := H.relM u₀ hu₀ w (Or.inl h0')
    rw [p1bxMM, if_pos h0', p1bxMM, if_pos h0] at h2
    change g.φ ((φp).symm (φp (p1NPre p1NLoc (ηA (x u₀)) (Sum.inr (Cm (κf u₀) w))))) ∈ _
    rw [h1, ← h2]
    exact p1ng1_inr_source _ _
  obtain ⟨O, Ge, hO, hKO, hGe, hsrc, heq⟩ := p1ng1_exists_ext g.smooth_φ hK hKs
  obtain ⟨S₀, hS₀, hev⟩ := p1ng1_exists_nbhd hA C.δ C.h0 C.hmono hD hs0 hO (x u₀)
    fun y => hKO ⟨y, rfl⟩
  refine ⟨O, Ge, S₀, ⟨hO, hGe, hsrc, heq⟩, hS₀, ?_⟩
  filter_upwards [hev] with x hx hsm a ha
  obtain ⟨x1, x2, x3⟩ := hx
  obtain ⟨ζ, d, hζ, -⟩ := hsm
  have hh : ∀ s t : ℝ, S₀ ≤ s → 1 / 2 ≤ p1nsHt (zyPS (s + 1, t)) := fun s t hs => by
    linarith [p1bx11_ht' (s := s) (by linarith) t]
  have key : ∀ s t : ℝ, S₀ ≤ s → (a ≠ 0 ∧ s ≤ glLength a - S₀) →
      p1bu1G a (ηA x) (zyPS (s + 1, t)) ∈ (φp).source ∧
        φp (p1bu1G a (ηA x) (zyPS (s + 1, t))) ∈ O := fun s t hs h =>
    ⟨p1bu1G_source _ (hh s t hs), x3 stdCutoff isCutoff_stdCutoff a d ζ hζ s hs h.2 t⟩
  constructor
  · intro s t hs h
    by_cases ha0 : a = 0
    · rw [p1bxMP, if_pos ha0]
      exact ⟨p1bxPre_inl_source _ (hh s t hs), x2 s hs t⟩
    · rw [p1bxMP, if_neg ha0]
      exact key s t hs ⟨ha0, h.resolve_left ha0⟩
  · intro s t hs h
    by_cases ha0 : a = 0
    · rw [p1bxMM, if_pos ha0]
      exact ⟨p1bxPre_inr_source _ _, x1 _⟩
    · rw [p1bxMM, if_neg ha0, zyI_PS (p1bx11_mem ha ha0)]
      have e : ((glLength a + 2 - (1 - s, -t).1, glTwist a - (1 - s, -t).2) : ℝ × ℝ) =
          ((glLength a + s) + 1, glTwist a - -t) := Prod.ext (by
        change glLength a + 2 - (1 - s) = glLength a + s + 1; ring) rfl
      rw [e]
      exact key _ _ (by linarith [h.resolve_left ha0]) ⟨ha0, by linarith⟩

/-- **The relations `P1bxMix`** for small parameters. -/
theorem P1bwtTr.mix {q : SS} (hq : q ∈ G) {S S' ε : ℝ} (hS : 1 ≤ S) (hSS : S + 1 ≤ S')
    (hε : ∀ b ∈ t4kΛ, ‖b‖ < ε → (∀ z, p1nsHt z ≤ p1nnHs S' → zyB b z = 1) ∧
      ∀ w, p1nsHt w ≤ p1nnHs S' → zyB b (t4kI b w) = 0) {c : ℂ} (hc : c ∈ t4kΛ) (hcε : ‖c‖ < ε)
    (hq1 : ‖a q‖ < ε) (hq2 : ‖a' q‖ < ε)
    (hd : ∀ z, p1nsHt z ≤ p1nnHs (S + 1) → p1nsHt (Dm (κf q) z) ≤ p1nnHs S')
    (hcm : ∀ z, p1nsHt z ≤ p1nnHs (S + 1) → p1nsHt (Cm (κf q) z) ≤ p1nnHs S') :
    P1bxMix g (Dm (κf q)) (Cm (κf q)) (a q) (a' q) c (ηA (x q)) (ηB (x' q)) S := by
  have hlow : ∀ z, p1bxTh S z ≠ 1 → p1nsHt z ≤ p1nnHs (S + 1) := fun z hz => by
    by_contra hh
    exact hz (p1bxTh_one (not_le.1 hh).le)
  have hlow' : ∀ z, p1nsHt z ≤ p1nnHs (S + 1) → p1nsHt z ≤ p1nnHs S' := fun z hz =>
    hz.trans (p1nnHs_mono' hSS)
  have b1 := H.neck.lt_half q hq
  have b2 := H.neck.lt_half' q hq
  refine ⟨hS, b1, b2, hc, H.neck.zero_iff q hq, H.relP q hq, H.relM q hq, H.conj q hq,
    fun z hz => ?_, fun w hw => ?_⟩
  · have h1 := hlow z hz
    refine ⟨(hε c hc hcε).1 z (hlow' z h1), (hε c hc hcε).1 _ (hd z h1), ?_, ?_⟩
    · by_cases h : (a q) = 0
      · exact Or.inl h
      · exact Or.inr ((hε _ (p1bx11_mem b1 h) hq1).1 _ (hd z h1))
    · by_cases h : (a' q) = 0
      · exact Or.inl h
      · exact Or.inr ((hε _ (p1bx11_mem b2 h) hq2).1 _ (hlow' z h1))
  · have h1 := hlow w hw
    refine ⟨(hε c hc hcε).2 w (hlow' w h1), (hε c hc hcε).2 _ (hcm w h1), ?_, ?_⟩
    · by_cases h : (a q) = 0
      · exact Or.inl h
      · exact Or.inr ((hε _ (p1bx11_mem b1 h) hq1).2 _ (hcm w h1))
    · by_cases h : (a' q) = 0
      · exact Or.inl h
      · exact Or.inr ((hε _ (p1bx11_mem b2 h) hq2).2 _ (hlow' w h1))

end Tr

/-! ## 3. The fibre maps -/

section Main

variable (C : NTChart sphTree2 ntCentre2) (hC1 : ∀ o, C.A.s0 o = 1)
  {As : SectionAtlas (E := E2) sphere3 ncMU} (hAs : DiscsInCharts As)
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (hD : P1NDense hA C.δ C.h0 C.hmono) (hG : GlueCharts A) (hs1 : ∀ j, A.s0 j = 1)
  {Bt : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hB : IsStdNeck Bt)
  (hDB : P1NDense hB C.δ C.h0 C.hmono) (hGB : GlueCharts Bt) (hsB : ∀ j, Bt.s0 j = 1)
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {W : ScBanach}
  {P Pn : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Pn] [NormedSpace ℝ Pn] [FiniteDimensional ℝ Pn]

set_option hygiene false in
local notation "EA" => p1NEuSc hA C.δ C.h0 C.hmono hD
set_option hygiene false in
local notation "ηA" => p1NEta hA C.δ C.h0 C.hmono hD
set_option hygiene false in
local notation "EB" => p1NEuSc hB C.δ C.h0 C.hmono hDB
set_option hygiene false in
local notation "ηB" => p1NEta hB C.δ C.h0 C.hmono hDB
set_option hygiene false in
local notation "SS" => (parDom V W) 0

variable {G : Set SS} {a a' : SS → ℂ} {x : SS → (EA) 0} {x' : SS → (EB) 0}
  {g : HolAutS2} {Λ : Set P}
  {Dm Cm : P → S2D} {Nd Nc : P × S2 → S2} {κf : SS → P} {κn : SS → Pn} {B : Set Pn} {N : ℕ}
  {h₁ : ℝ} {Ψp Ψm : Pn × (ℝ × ℝ) → ℝ × ℝ}

include hC1 hAs hG hs1 hGB hsB in
/-- **The fibre maps near a map with a node.** -/
theorem p1bwt_exists (H : P1bwtTr C hA hD hB hDB G a a' x x' g Λ Dm Cm Nd Nc κf κn B N h₁ Ψp Ψm)
    {b₀ : (p1ndtD2 C.δ C.h0 C.hmono) 0} (hb₀ : P1bxBg C.δ C.h0 C.hmono b₀)
    (hbs : b₀ ∈ (p1ndtD2 C.δ C.h0 C.hmono).smooth)
    {r : ℝ} (hr0 : 0 < r) {u₀ : SS} (hu₀ : u₀ ∈ G) (h0 : a u₀ = 0)
    (hr : P1bwtRad hA C.δ C.h0 C.hmono hD As (x u₀) r)
    (hr' : P1bwtRad hB C.δ C.h0 C.hmono hDB As (x' u₀) r)
    (hsm : ∀ᶠ y in 𝓝 (x u₀), P1bxSmN C.δ C.h0 C.hmono hA hD y) :
    ∃ (G' : Set SS) (T : SS → (ntFib C) 0 →L[ℝ] (ntFib C) 0), IsOpen G' ∧ u₀ ∈ G' ∧ G' ⊆ G ∧
      P1BvFib (V := V) (W := W) (X := ntFib C) (Y := ntFib C) G' T ∧
      ∀ q ∈ G', ∀ w, P1bxGoal C g (Dm (κf q)) (Cm (κf q)) (a q) (a' q) (ηA (x q)) (ηB (x' q))
        w (T q w) := by
  classical
  have hGo := H.isOpen
  have h0' := H.zero hu₀ h0
  obtain ⟨O, Ge, S₀, Tg, hS₀, hreg⟩ := H.exists_reg (fun j => (hs1 j).ge) hu₀ h0
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h₁1 := H.neck.one_le
  obtain ⟨S, hS, hdisc⟩ := p1bx9_exists_S (p1bvA0 C) (p1bvA0_glue C) (S₀ + 1 + h₁ + N)
  have hS1 : 1 ≤ S := by linarith
  obtain ⟨S₁, hS₁, hd⟩ := p1bx17_maps H.Λ_open H.Nd_smooth H.Nd_eq (H.maps hu₀) (H.fixD hu₀ h0)
    (S + 1)
  obtain ⟨S₂, hS₂, hcm⟩ := p1bx17_maps H.Λ_open H.Nc_smooth H.Nc_eq (H.maps hu₀) (H.fixC hu₀ h0)
    (S + 1)
  set S' := max S₁ S₂ with hS'
  obtain ⟨ε, hε, hεb⟩ := p1bx17_small_b S'
  -- the fixed parameter
  set m : ℝ := min (min ε r) (min (ntSpA1 C) (1 / 2)) with hm
  have hm0 : 0 < m := lt_min (lt_min hε hr0) (lt_min (ntSpA1_pos C) (by norm_num))
  set c : ℂ := ((m / 2 : ℝ) : ℂ) with hc
  have hcn : ‖c‖ = m / 2 := by
    rw [hc, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hcm' : ‖c‖ < m := by rw [hcn]; linarith
  have hcε : ‖c‖ < ε := hcm'.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hcr : ‖c‖ < r := hcm'.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hcA : ‖c‖ < ntSpA1 C := hcm'.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hcΛ : c ∈ t4kΛ := ⟨fun h => by rw [h, norm_zero] at hcn; linarith,
    hcm'.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  -- the neighbourhood
  have hκc : ContinuousAt κf u₀ :=
    (H.κf_smooth.isSc1.isSc0.continuousOn_base).continuousAt (hGo.mem_nhds hu₀)
  have c1 : ContinuousAt (fun q : SS => a q) u₀ :=
    (H.a_smooth.isSc1.isSc0.continuousOn_base).continuousAt (hGo.mem_nhds hu₀)
  have c2 : ContinuousAt (fun q : SS => x q) u₀ :=
    (H.smooth.isSc1.isSc0.continuousOn_base).continuousAt (hGo.mem_nhds hu₀)
  have c3 : ContinuousAt (fun q : SS => a' q) u₀ :=
    (H.a'_smooth.isSc1.isSc0.continuousOn_base).continuousAt (hGo.mem_nhds hu₀)
  have ev : ∀ᶠ q in 𝓝 u₀, q ∈ G ∧ ‖a q‖ < ε ∧ ‖a' q‖ < ε ∧ P1bxSmN C.δ C.h0 C.hmono hA hD (x q) ∧
      (∀ z, p1nsHt z ≤ p1nnHs (S + 1) → p1nsHt (Dm (κf q) z) ≤ p1nnHs S₁) ∧
      (∀ z, p1nsHt z ≤ p1nnHs (S + 1) → p1nsHt (Cm (κf q) z) ≤ p1nnHs S₂) ∧
      (P1bxSmN C.δ C.h0 C.hmono hA hD (x q) → ∀ a : ℂ, ‖a‖ < 1 / 2 → P1bxReg O S₀ a (ηA (x q))) ∧
      (a q ≠ 0 → 4 * N + 2 + 2 * S₀ ≤ glLength (a q)) := by
    have e1 : ∀ᶠ q in 𝓝 u₀, ‖a q‖ < ε :=
      c1.norm.eventually (gt_mem_nhds (by change ‖a u₀‖ < ε; rw [h0, norm_zero]; exact hε))
    have e2 : ∀ᶠ q in 𝓝 u₀, ‖a' q‖ < ε :=
      c3.norm.eventually (gt_mem_nhds (by change ‖a' u₀‖ < ε; rw [h0', norm_zero]; exact hε))
    have e3 := c2.eventually hsm
    have e4 : ∀ᶠ q in 𝓝 u₀, a q ≠ 0 → 4 * (N : ℝ) + 2 + 2 * S₀ ≤ glLength (a q) := by
      have := eventually_le_glLength (4 * (N : ℝ) + 2 + 2 * S₀)
      have h5 : Tendsto (fun q : SS => a q) (𝓝 u₀) (𝓝 (0 : ℂ)) := h0 ▸ c1
      exact h5.eventually this
    filter_upwards [hGo.mem_nhds hu₀, e1, e2, e3, hκc.eventually hd, hκc.eventually hcm,
      c2.eventually hreg, e4] with q q1 q2 q3 q4 q5 q6 q7 q8
    exact ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩
  obtain ⟨G₁, hG₁, hG₁o, hu₁⟩ := _root_.mem_nhds_iff.1 ev
  have hG₁G : G₁ ⊆ G := fun q hq => (hG₁ hq).1
  have hd₁ : IsScDomain (parDom V W) G₁ := (relOpen_of_isOpen hG₁o).isScDomain
  have hmix : ∀ q ∈ G₁, P1bxMix g (Dm (κf q)) (Cm (κf q)) (a q) (a' q) c (ηA (x q)) (ηB (x' q)) S :=
    fun q hq => by
      obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := hG₁ hq
      exact H.mix q1 hS1 (hS₁.trans (le_max_left _ _)) hεb hcΛ hcε q2 q3
        (fun z hz => (q5 z hz).trans (p1nnHs_mono' (le_max_left _ _)))
        fun z hz => (q6 z hz).trans (p1nnHs_mono' (le_max_right _ _))
  -- the far parts
  have hΩ₁ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ fun z => 1 - p1bxTh S z :=
    contMDiff_const.sub (contMDiff_p1bxTh S)
  have hΩ₂ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ fun z => 1 - p1bxTh S (t4kI c z) :=
    contMDiff_const.sub ((contMDiff_p1bxTh S).comp (t4kI c).contMDiff)
  obtain ⟨G₂, hG₂o, hu₂, hG₂, -, T₁, hT₁, hT₁s⟩ := p1bwt_exists_far C hAs C.δ C.h0 C.hmono hA hD hG
    hs1 hB hDB hGB hsB hC1 hG₁o hu₁
    (H.smooth.of_subset hd₁ hG₁G) (H.smooth'.of_subset hd₁ hG₁G) hr hr' hcΛ hcr hcA g hΩ₁ H.Λ_open
    H.Nd_smooth H.Nd_eq H.holD (H.κf_smooth.of_subset hd₁ hG₁G) (H.maps hu₀)
  obtain ⟨G₃, hG₃o, hu₃, hG₃, -, T₂, hT₂, hT₂s⟩ := p1bwt_exists_far C hAs C.δ C.h0 C.hmono hA hD hG
    hs1 hB hDB hGB hsB hC1 hG₁o hu₁
    (H.smooth.of_subset hd₁ hG₁G) (H.smooth'.of_subset hd₁ hG₁G) hr hr' hcΛ hcr hcA g hΩ₂ H.Λ_open
    (Nf := fun p => t4kI c (Nc (p.1, t4kI c p.2)))
    (fun κ hκ y => by
      have h1 : ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) ∞
          (fun p : P × S2 => (p.1, t4kI c p.2)) (κ, y) :=
        contMDiffAt_fst.prodMk ((t4kI c).contMDiff.contMDiffAt.comp (κ, y) contMDiffAt_snd)
      exact (t4kI c).contMDiff.contMDiffAt.comp (κ, y)
        (ContMDiffAt.comp (κ, y) (H.Nc_smooth κ hκ (t4kI c y)) h1))
    (D := fun κ => p1bxHat c (Cm κ))
    (fun κ hκ y => congrArg (t4kI c) (H.Nc_eq κ hκ (t4kI c y)))
    (fun κ hκ => p1bx17_holo_trans (p1bx17_holo_trans (p1bx17_I_holo c) (H.holC κ hκ))
      (p1bx17_I_holo c))
    (H.κf_smooth.of_subset hd₁ hG₁G) (H.maps hu₀)
  -- the neck part
  have hd₄ : IsOpen (G₂ ∩ G₃) := hG₂o.inter hG₃o
  have h4G₁ : G₂ ∩ G₃ ⊆ G₁ := fun q hq => hG₂ hq.1
  have h4G : G₂ ∩ G₃ ⊆ G := h4G₁.trans hG₁G
  have hd₅ : IsScDomain (parDom V W) (G₂ ∩ G₃) := (relOpen_of_isOpen hd₄).isScDomain
  obtain ⟨T₃, hT₃, hT₃s⟩ := p1bwt_exists_neckPart C hC1 hA hD hs1 (H.neck.mono h4G) hb₀ Tg hS₀ hS
    hd₄ (H.a_smooth.of_subset hd₅ h4G) (H.smooth.of_subset hd₅ h4G) hbs
    (H.κn_smooth.of_subset hd₅ h4G) hdisc
    (fun q hq => (hG₁ (h4G₁ hq)).2.2.2.1)
    (fun q hq => (hG₁ (h4G₁ hq)).2.2.2.2.2.2.1 (hG₁ (h4G₁ hq)).2.2.2.1 _
      (H.neck.lt_half q (h4G hq)))
    (fun q hq => (hG₁ (h4G₁ hq)).2.2.2.2.2.2.2)
    (fun q hq => H.holD _ (H.maps (h4G hq))) (fun q hq => H.holC _ (H.maps (h4G hq)))
  refine ⟨G₂ ∩ G₃, fun q => T₁ q + T₂ q + T₃ q, hd₄, ⟨hu₂, hu₃⟩, h4G,
    ((hT₁.mono hd₄ inter_subset_left).add hd₄ (hT₂.mono hd₄ inter_subset_right)).add hd₄ hT₃, ?_⟩
  intro q hq w F hF hw
  have M := hmix q (h4G₁ hq)
  obtain ⟨ν, -, n2, n3, n4⟩ := hT₃s q hq F w hF hw
  have r1 := hT₁s q hq.1 (p1bx18_rel1 M) F w hF hw
  have r2 := hT₂s q hq.2 (p1bx18_rel2 M) F w hF hw
  refine ⟨p1bxF' g (Dm (κf q)) (Cm (κf q)) M.mem (ηA (x q)) (ηB (x' q)) S F ν,
    (r1.add r2).add n2, fun h => p1bx16_zero M n3 n4 h, fun ha' => p1bx16_ne M n3 n4 ha'.1 ha'⟩

end Main

end GWMemoir
