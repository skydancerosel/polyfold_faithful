import GWMemoir.G2F5
import GWMemoir.G2F6
import GWMemoir.G2F2

/-!
# The natural orientation over the charts of `Z`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.11 (p. 8),
Theorem 1.12, for the null-homotopic stable maps of genus `1` into `E / Λ`; 2021 book,
Definitions 6.6.16, 12.5.4, 16.6.5.

* `g2fO0`: the natural orientation of `(τ, w) ↦ D_τ w` over `{Re τ > 0} × K_c`.
* **`g2f_indep`**: all readings of a chart of stable maps give the same orientation.
* **`g2f_chart_exists`**: over a chart which has readings off a set with thin complement there is
  exactly one orientation of the Cauchy–Riemann section which is read as the natural one.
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

local notation "SL2" => Matrix.SpecialLinearGroup (Fin 2) ℤ

section Nat

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (L : TorusLattice E) (J : AlmostComplexStructure E E) {J₀ : E →L[ℝ] E}
  (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (F : FormGlueN A) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) {β : ℝ → ℝ} (hβ : IsCutoff β) {c : ℂ}
  (hc0 : c ≠ 0) (hc1 : ‖c‖ < gwIsoKP_a1 A hF)

local notation "KK" => g1ya_K S j hD hS hF hδ0 hβ hc0 hc1
local notation "XK" => g1za_XK J S j h0 hmono hS hF hβ hc1
local notation "RK" => g2b_rdK S j hD hS hF hδ0 hβ hc0 hc1
local notation "RX" => g2b_rdX J S j (h0 := h0) (hmono := hmono) F hS hF hβ hc0 hc1
local notation "GK" => g2b_GK S j hD hS hF hδ0 hβ hc0 hc1
local notation "FAM" => gwIsoFT_fam J S j δ h0 hmono hS hF hβ
local notation "UU" => g2b_dom (KK)
local notation "hU" => relOpen_of_isOpen (g2b_isOpen_dom (Y := KK))
local notation "u0" => g2b_o0 S j hD hS hF hδ0 hβ hc0 hc1
local notation "PB" => LocalBundle.basePolyfold hU u0
local notation "BB" => LocalBundle.bundle (XK) hU u0
local notation "SEC" => LocalBundle.sec (U := UU) (g2b_sec (RK) (RX) J₀)
local notation "TB" => g2f_std_tame S j hD hS hF hδ0 hβ hc0 hc1
local notation "BM" => g2f_std_bump S j hD hS hF hδ0 hβ hc0 hc1

/-! ## 1. The natural orientation over the standard torus chart -/

include hsq in
theorem g2f_std_fred : (BB).IsScFredholmSectionTame SEC :=
  (g2b_isScFredholmSectionTame (RK) (RX) J₀ (g2d_sq hsq) u0).2

/-- **The natural orientation of `(τ, w) ↦ D_τ w`**: the one which is complex at every smooth
point (`g2f_exists`). -/
def g2fO0 : ∀ x (hs : x ∈ (PB).smoothSet), Orx SEC
    (g2f_std_fred J hsq S j hD F hS hF hδ0 hβ hc0 hc1).toIsScFredholmSection x hs :=
  (g2f_exists (RK) (RX) (g2d_sq hsq) u0 TB BM
    (g2f_std_fred J hsq S j hD F hS hF hδ0 hβ hc0 hc1)).choose

local notation "O0" => g2fO0 J hsq S j hD F hS hF hδ0 hβ hc0 hc1
local notation "F0" => g2f_std_fred J hsq S j hD F hS hF hδ0 hβ hc0 hc1

theorem g2fO0_or : P1onIsSectionOr (F0) (O0) :=
  (g2f_exists (RK) (RX) (g2d_sq hsq) u0 TB BM (F0)).choose_spec.1.1

theorem g2fO0_cx : ∀ x hs, P1zbCx (B := BB) (F0).toIsScFredholmSection (g2fj J₀) (g2fT (GK))
    (g2fJF (RX) J₀) x hs ((O0) x hs) :=
  (g2f_exists (RK) (RX) (g2d_sq hsq) u0 TB BM (F0)).choose_spec.1.2

/-! ## 2. The charts of stable maps -/

variable {Ob : Set (StableMap (torusOmega L J₀ hsq hskew) 1 3 (δ 0))}
  {hfin : ∀ α ∈ Ob, ∀ β ∈ Ob, Finite (StableMap.Iso α β)}
  {Ψ : (gwSub Ob hfin).Uniformizer} {C : G2dCh Ψ (gwIsoFT_fam J S j δ h0 hmono hS hF hβ)}

local notation "RD" => G2fRd L J hsq hskew S j hD F hS hF hδ0 hβ hc0 hc1

/-- **The transition between two readings preserves the natural orientation.** -/
theorem g2f_trans_nat {U V : Set Ψ.O} {U' V' : Set UU} {R₁ : LocalIso C.data.B (BB) U U'}
    {R₂ : LocalIso C.data.B (BB) V V'} (h₁ : (RD) C R₁) (h₂ : (RD) C R₂)
    (he : EqOn SEC ((R₁.symm.trans R₂).Ψ ∘ SEC ∘ (R₁.symm.trans R₂).ϕ) (U' ∩ R₁.symm.ϕ ⁻¹' V))
    (a : UU) (ha : a ∈ U' ∩ R₁.symm.ϕ ⁻¹' V) (has : a ∈ (PB).smoothSet) :
    (R₁.symm.trans R₂).orxVia (F0).toIsScFredholmSection (F0).toIsScFredholmSection he
      (BM).hasScPlusSectionsThrough (BM).hasScPlusSectionsThrough ha has
        ((O0) _ (((R₁.symm.trans R₂).mem_smoothSet_iff ha).1 has)) = (O0) a has := by
  refine g2f_auto L.Λ (RK) (RX) u0 L.sep TB BM (F0) (g2fO0_or J hsq S j hD F hS hF hδ0 hβ hc0 hc1)
    (g2fO0_cx J hsq S j hD F hS hF hδ0 hβ hc0 hc1) (R₁.symm.trans R₂) he ?_ ?_ ha has
  · intro b hb v w hvw
    have hg := R₁.base.mapsTo_inv hb.1
    have hv : ∀ x : LocalBundle.proj (E := parDom ℂ (KK)) (U := UU) (F := XK) ⁻¹' {b},
        C.data.p (R₁.Ψ x) = R₁.g b ∧ R₁.Φ (R₁.Ψ x) = x := fun x => by
      have hx : LocalBundle.proj (E := parDom ℂ (KK)) (U := UU) (F := XK) x.1 = b := x.2
      exact ⟨(R₁.covers_inv x.1 (by rw [hx]; exact hb.1)).trans (congrArg R₁.g hx),
        R₁.zero.right_inv x.1 (by rw [mem_preimage, hx]; exact hb.1)⟩
    have h := h₁.JF h₂ hg hb.2 (hv v).1 (hv (g2fJF (RX) J₀ b v)).1 (by
      rw [(hv v).2, (hv (g2fJF (RX) J₀ b v)).2, g2fJF_snd])
    refine Prod.ext ?_ ?_
    · have hx : LocalBundle.proj (E := parDom ℂ (KK)) (U := UU) (F := XK)
        (g2fJF (RX) J₀ b v).1 = b := (g2fJF (RX) J₀ b v).2
      refine ((R₁.symm.trans R₂).covers _ (by rw [hx]; exact hb)).trans ?_
      rw [hx]
      exact (g2fJF (RX) J₀ _ w).2.symm
    · refine h.trans ?_
      rw [g2fJF_snd]
      exact congrArg (fun y : UU × (XK) 0 => g2fPost (RX) J₀ 0 y.2) hvw
  · intro b hb
    obtain ⟨B, l, hl, h, -⟩ := h₁.tr h₂ (R₁.base.mapsTo_inv hb.1) hb.2
    rw [R₁.base.right_inv b hb.1] at h
    exact ⟨B, l, hl, h⟩

variable {g : ∀ q, C.data.rep.L q} (hg : G2dCR C (torusJ L J₀ hsq) g)
  (hX : Ψ.P.IsTame) (hb : Ψ.P.AdmitsBumpFunctions)
  (hft : C.data.B.IsScFredholmSectionTame fun q => C.data.lift q (g q))

/-- The readings of a chart, as a set of local isomorphisms. -/
def g2fRR (C : G2dCh Ψ (gwIsoFT_fam J S j δ h0 hmono hS hF hβ)) (U : Set Ψ.O) (U' : Set UU)
    (R : LocalIso C.data.B (BB) U U') : Prop := (RD) C R

local notation "RDS" => g2fRR L J hsq hskew S j hD F hS hF hδ0 hβ hc0 hc1

/-- **`o` is read as the natural orientation at `q`**: `o(q) = R^* o₀(R q)` for every reading `R`
at `q`. -/
def G2fNatAt (o : ∀ x (hx : x ∈ Ψ.P.smoothSet),
      Orx (fun q => C.data.lift q (g q)) hft.toIsScFredholmSection x hx) (q : Ψ.O) : Prop :=
  G2fAt hb hft (BM) (F0) (O0) ((RDS) C) o q

include hg in
/-- **All readings at a point of a chart give the same orientation.** -/
theorem g2f_indep : G2fIndep hb hft (BM) (F0) (O0) ((RDS) C) := by
  intro q hs U U' R V V' Q hR hQ h h' hq hq'
  exact g2f_abs_agree (F0).toIsScFredholmSection hft.toIsScFredholmSection
    (BM).hasScPlusSectionsThrough hb.hasScPlusSectionsThrough (fun _ => rfl) h h' hq hq' hs
    fun he a ha has => g2f_trans_nat L J hsq hskew S j hD F hS hF hδ0 hβ hc0 hc1 hR hQ he a ha has

local notation "NAT" => G2fNatAt L J hsq hskew S j hD F hS hF hδ0 hβ hc0 hc1

include hg hX in
/-- **The natural orientation over a chart** which has readings at the points of a set `T` with
thin complement: there is exactly one orientation of the Cauchy–Riemann section which is read as
the natural one at the points of `T`. -/
theorem g2f_chart_exists {T : Set Ψ.O} (hT : P1ohThin T)
    (hTe : ∀ q ∈ T, ∃ (U : Set Ψ.O) (U' : Set UU) (R : LocalIso C.data.B (BB) U U'),
      q ∈ U ∧ (RD) C R) :
    ∃! o : ∀ x (hx : x ∈ Ψ.P.smoothSet),
        Orx (fun q => C.data.lift q (g q)) hft.toIsScFredholmSection x hx,
      P1onIsSectionOr hft o ∧ ∀ q ∈ T, (NAT) hb hft o q :=
  g2f_abs_exists (hX := hX) (hX₀ := TB) (g2fO0_or J hsq S j hD F hS hF hδ0 hβ hc0 hc1) hT
    (fun _ _ _ hR => G2fRd.sec hR hg)
    (g2f_indep L J hsq hskew S j hD F hS hF hδ0 hβ hc0 hc1 hg hb hft) hTe

include hX in
/-- It is then read as the natural one at every point at which there is a reading. -/
theorem g2f_chart_at {T : Set Ψ.O} (hT : P1ohThin T)
    {o : ∀ x (hx : x ∈ Ψ.P.smoothSet),
      Orx (fun q => C.data.lift q (g q)) hft.toIsScFredholmSection x hx}
    (ho : P1onIsSectionOr hft o) (hoT : ∀ q ∈ T, (NAT) hb hft o q) (q : Ψ.O) :
    (NAT) hb hft o q :=
  g2f_abs_at (hX := hX) (hX₀ := TB) (g2fO0_or J hsq S j hD F hS hF hδ0 hβ hc0 hc1) hT ho hoT q

/-! ## 3. Isomorphisms of stable maps -/

/-- **`T : B_C|V ≅ B_{C'}|V'` is given by isomorphisms of stable maps**: over `q` there is an
isomorphism from the object of `q` to the one of `T(q)` along which the forms of `k` and `T(k)`
correspond. -/
def G2fGeo {Ψ' : (gwSub Ob hfin).Uniformizer} (C : G2dCh Ψ (gwIsoFT_fam J S j δ h0 hmono hS hF hβ))
    (C' : G2dCh Ψ' (gwIsoFT_fam J S j δ h0 hmono hS hF hβ)) {V : Set Ψ.O} {V' : Set Ψ'.O}
    (T : LocalIso C.data.B C'.data.B V V') : Prop :=
  ∀ q ∈ V, ∃ a : Ψ.Trans Ψ', a.src = q ∧ a.tgt = T.ϕ q ∧ ∀ k : C.data.K, C.data.p k = q →
    G2dRel a.mor.1 (C.sg a.src (g2dx (FAM) k)) (C'.sg a.tgt (g2dx (FAM) (T.Φ k)))

variable {Ψ' : (gwSub Ob hfin).Uniformizer}
  {C' : G2dCh Ψ' (gwIsoFT_fam J S j δ h0 hmono hS hF hβ)}

theorem G2fGeo.symm {V : Set Ψ.O} {V' : Set Ψ'.O} {T : LocalIso C.data.B C'.data.B V V'}
    (h : G2fGeo L J hsq hskew S j hS hF hβ C C' T) :
    G2fGeo L J hsq hskew S j hS hF hβ C' C T.symm := by
  intro q hq
  obtain ⟨a, h1, h2, h3⟩ := h _ (T.base.mapsTo_inv hq)
  rw [T.base.right_inv q hq] at h2
  refine ⟨a.inv, h2, h1, fun k hk => ?_⟩
  have hk' : C'.data.p k ∈ V' := by rw [hk]; exact hq
  have h4 := h3 (T.Ψ k) ((T.covers_inv k hk').trans (congrArg T.g hk))
  rw [T.zero.right_inv k hk'] at h4
  exact G2dRel.inv_sub h4

variable {g' : ∀ q, C'.data.rep.L q} (hg' : G2dCR C' (torusJ L J₀ hsq) g')
  (hX' : Ψ'.P.IsTame) (hb' : Ψ'.P.AdmitsBumpFunctions)
  (hft' : C'.data.B.IsScFredholmSectionTame fun q => C'.data.lift q (g' q))

include hg hg' hX hX' in
/-- **The natural orientations of two charts correspond under the isomorphisms of stable maps.** -/
theorem g2f_chart_nat {T : Set Ψ.O} (hT : P1ohThin T)
    (hTe : ∀ q ∈ T, ∃ (U : Set Ψ.O) (U' : Set UU) (R : LocalIso C.data.B (BB) U U'),
      q ∈ U ∧ (RD) C R)
    {o : ∀ x (hx : x ∈ Ψ.P.smoothSet),
      Orx (fun q => C.data.lift q (g q)) hft.toIsScFredholmSection x hx}
    {o' : ∀ x (hx : x ∈ Ψ'.P.smoothSet),
      Orx (fun q => C'.data.lift q (g' q)) hft'.toIsScFredholmSection x hx}
    (ho : P1onIsSectionOr hft o) (hoT : ∀ q ∈ T, (NAT) hb hft o q) (ho' : P1onIsSectionOr hft' o')
    (hoA : ∀ q, (NAT) hb' hft' o' q) {V : Set Ψ.O} {V' : Set Ψ'.O}
    (Q : LocalIso C.data.B C'.data.B V V') (hQ : G2fGeo L J hsq hskew S j hS hF hβ C C' Q)
    (he : EqOn (fun q => C.data.lift q (g q)) (Q.Ψ ∘ (fun q => C'.data.lift q (g' q)) ∘ Q.ϕ) V)
    (q : Ψ.O) (hq : q ∈ V) (hs : q ∈ Ψ.P.smoothSet) (q' : Ψ'.O) (hs' : q' ∈ Ψ'.P.smoothSet)
    (h : Q.ϕ q = q') :
    o q hs = Q.orxViaAt hft.toIsScFredholmSection hft'.toIsScFredholmSection he
      hb.hasScPlusSectionsThrough hb'.hasScPlusSectionsThrough hq hs h (o' q' hs') :=
  g2f_abs_nat (hX := hX) (hX' := hX') (hX₀ := TB) (RR := (RDS) C) (RR' := (RDS) C') hT
    (fun _ _ _ hR => G2fRd.sec hR hg) (fun _ _ _ hR => G2fRd.sec hR hg') hTe ho hoT ho' hoA Q he
    (fun _ _ _ hR => G2fRd.comp Q.symm (G2fGeo.symm L J hsq hskew S j hS hF hβ hQ) hR) q hq hs
    q' hs' h

end Nat

end GWMemoir
