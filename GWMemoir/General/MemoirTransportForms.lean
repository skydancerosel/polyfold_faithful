import GWMemoir.General.MemoirTransport

/-!
# Fields of linear maps of `TQ` and the hat gluing of the forms

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6 (3.9), §4.1, (4.2)–(4.5).

Let `B(p, v) : T_pQ → T_pQ` be a smooth field of `J`-linear maps which depend on a vector `v ∈ T_pQ`; the case used later is
`B = Γ'(exp_p(v), p)⁻¹ ∘ Γ(exp_p(v), p)` for two families `Γ`, `Γ'` as in (3.9).  For the parameters `(a, η)` the form `ξ'` along `u`
is defined for a form `ξ` along `u` by the two equations

  `⊕̂_a(ξ') = B(⊕_a u, ⊕_a η) ∘ ⊕̂_a(ξ)`,  `⊖̂_a(ξ') = ⊖̂_a(ξ)`,

the second one on the cylinders of the nodal points `x` with `a_x ≠ 0`.

## Main definitions and results

* `HolAtlas.fieldGlue`: the map `ζ ↦ B ∘ ζ` of the forms over `S_a`; `HolAtlas.isGluedForm_fieldGlue`;
* **`HolAtlas.fieldForm`**: the solution `ξ'` of the two equations; `HolAtlas.isForm_fieldForm`;
  **`HolAtlas.hatTotalGlue_fieldForm`**, **`HolAtlas.hatAntiGlue_fieldForm`**: the equations;
  `HolAtlas.projForm_fieldForm`: `ρ_a ξ' = ξ'` if `ρ_a ξ = ξ`;
* `HolAtlas.formVal_fieldForm`: the values on the necks; `HolAtlas.fieldForm_disc`: the values on the discs of the atlas.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Module Metric
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff βa F3 glLength glTwist)

noncomputable section

namespace GWMemoir.General

open HolAtlas (rd rdInv)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {J : AlmostComplexStructure E Q}

namespace HolAtlas

variable {m : ℕ} {X : NodalSurface m} {u : X.S → Q} (A : HolAtlas (E := E) X u) (B : TangentField J)
  (β : ℝ → ℝ) (a : X.nodes → ℂ) (η : Section E X)

/-! ## 1. The map of the forms over the glued surface -/

open Classical in
/-- **The map `ζ ↦ B ∘ ζ`** of the forms over `S_a`, along `⊕_a η`. -/
def fieldGlue (ζ : Form E X × (nodalPts X → ℝ × ℝ → E)) : Form E X × (nodalPts X → ℝ × ℝ → E) :=
  (fun z => if z ∈ A.glueCore a then (B.map (vecAt u η z)).comp (ζ.1 z) else 0,
    fun x p => if a (nodeOf x) ≠ 0 ∧ p.1 ∈ Icc 0 (lenAt a x) then
      B.read (A.neckQ x) (A.glueU β a x p, A.glueH β a η x p) (ζ.2 x p) else 0)

variable (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u)

/-- **The form `ξ'` with `⊕̂_a(ξ') = B ∘ ⊕̂_a(ξ)` and `⊖̂_a(ξ') = ⊖̂_a(ξ)`.** -/
def fieldForm (ξ : Form E X) : Form E X :=
  A.hatUnglue (ComplexAlong.of J hu) β a (A.fieldGlue B β a η (A.hatTotalGlue β a ξ)) +
    A.hatCap β a (ComplexAlong.of J hu) (A.hatAntiGlue β a ξ)

variable {A B β a η}

lemma fieldGlue_core (ζ : Form E X × (nodalPts X → ℝ × ℝ → E)) {z : X.S} (hz : z ∈ A.glueCore a) :
    (A.fieldGlue B β a η ζ).1 z = (B.map (vecAt u η z)).comp (ζ.1 z) := if_pos hz

lemma fieldGlue_neck (ζ : Form E X × (nodalPts X → ℝ × ℝ → E)) {x : nodalPts X} (hx : a (nodeOf x) ≠ 0) {p : ℝ × ℝ}
    (hp : p.1 ∈ Icc 0 (lenAt a x)) : (A.fieldGlue B β a η ζ).2 x p =
      B.read (A.neckQ x) (A.glueU β a x p, A.glueH β a η x p) (ζ.2 x p) := if_pos ⟨hx, hp⟩

section Glued

variable {d : ℝ} (hd : 0 ≤ d) (hd' : d < 2 * Real.pi) (hη : SecClass 3 d u η) (hS : A.IsSeparated)
  (hA : A.DisjointNecks) (hβ : IsCutoff β) (ha : ∀ n, ‖a n‖ < 1 / 2)
  (hm : ∀ x y, s(x, y) ∈ X.nodes → u x = u y) (hO : ∀ z, vecAt u η z ∈ B.dom)
  (hN : ∀ x, a (nodeOf x) ≠ 0 → ∀ p : ℝ × ℝ, p.1 ∈ Icc 0 (lenAt a x) →
    (A.glueU β a x p, A.glueH β a η x p) ∈ B.readDom (A.neckQ x))

/-- The value of `B ∘ ξ` on `∂_s` in a neck. -/
lemma formVal_field {ξ ζ : Form E X} {x : nodalPts X} {p : ℝ × ℝ} (hp : 0 ≤ p.1)
    (h : ζ (A.neckPt x p) = (B.map (vecAt u η (A.neckPt x p))).comp (ξ (A.neckPt x p))) :
    A.formVal ζ x p = B.read (A.neckQ x) (A.neckU x p, A.nv η x p) (A.formVal ξ x p) := by
  rw [formVal_apply, formVal_apply, h]
  exact (B.read_rd (A.neckQ_mem x) (A.neck_image x _ (A.neckPt_mem hp)) _ _).symm

include hu hd hd' hη hS hA hβ ha hm hO hN in
/-- **The map takes continuous `(0,1)`-forms over `S_a` to such forms.** -/
theorem isGluedForm_fieldGlue {ζ : Form E X × (nodalPts X → ℝ × ℝ → E)}
    (hζ : A.IsGluedForm (ComplexAlong.of J hu) a ζ) :
    A.IsGluedForm (ComplexAlong.of J hu) a (A.fieldGlue B β a η ζ) where
  core_anti z hz hn v := by
    have h1 : ζ.1 z (X.j.J z v) = -(J.J (u z) (ζ.1 z v)) := hζ.core_anti z hz hn v
    rw [fieldGlue_core ζ hz]
    change B.map (vecAt u η z) (ζ.1 z (X.j.J z v)) = -(J.J (u z) (B.map (vecAt u η z) (ζ.1 z v)))
    rw [h1, map_neg]
    exact congrArg Neg.neg (B.comm _ (hO z) _)
  core_cont z hz hn κ hκ hzκ ψ hψ hs := by
    have hcs : IsContSection u η := hη.isContSection le_rfl hu.continuous
    have h1 := hζ.core_cont z hz hn κ hκ hzκ ψ hψ hs
    have h2 : ContinuousAt (fun z => (ψ (u z), rd ψ (u z) (η z))) z :=
      (ContinuousAt.comp (g := ψ) (ψ.continuousAt hs) hu.continuous.continuousAt).prodMk
        (hcs.continuousAt_rd hu.continuous hψ hs)
    have h3 : ContinuousAt (fun z => B.read ψ (ψ (u z), rd ψ (u z) (η z))) z :=
      ContinuousAt.comp (g := B.read ψ) (f := fun z => (ψ (u z), rd ψ (u z) (η z)))
        (B.contDiffAt_read hψ (B.mem_readDom hψ hs (hO z))).continuousAt h2
    have key : ∀ y ∈ A.glueCore a, u y ∈ ψ.source → formRead u κ ψ (A.fieldGlue B β a η ζ).1 y =
        B.read ψ (ψ (u y), rd ψ (u y) (η y)) (formRead u κ ψ ζ.1 y) := fun y hy hys => by
      rw [formRead, fieldGlue_core ζ hy]
      exact (B.read_rd hψ hys _ _).symm
    refine (h3.continuousWithinAt.clm_apply h1).congr_of_eventuallyEq ?_ (key z hz hs)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hu.continuous.continuousAt.eventually
      (ψ.open_source.mem_nhds hs))] with y hy hys using key y hy hys
  core_node z hz := by
    by_cases h : z ∈ A.glueCore a
    · rw [fieldGlue_core ζ h, hζ.core_node z hz, ContinuousLinearMap.comp_zero]
    · exact if_neg h
  periodic x s t := by
    by_cases h : a (nodeOf x) ≠ 0 ∧ s ∈ Icc 0 (lenAt a x)
    · rw [fieldGlue_neck ζ h.1 (p := (s, t + 1)) h.2, fieldGlue_neck ζ h.1 (p := (s, t)) h.2, glueU_periodic, glueH_periodic,
        hζ.periodic]
    · exact (if_neg h).trans (if_neg h).symm
  neck_cont x hx p hp := by
    have h1 : ContinuousAt (fun p => (A.glueU β a x p, A.glueH β a η x p)) p :=
      (contDiffAt_glueU hu hβ.smooth hp.1).continuousAt.prodMk
        (contDiffAt_glueH hu hd hd' hη hS hβ.smooth hp.1).continuousAt
    have h2 : ContinuousAt (fun p => B.read (A.neckQ x) (A.glueU β a x p, A.glueH β a η x p)) p :=
      ContinuousAt.comp (g := B.read (A.neckQ x)) (f := fun p => (A.glueU β a x p, A.glueH β a η x p))
        (B.contDiffAt_read (A.neckQ_mem x) (hN x hx p hp.1)).continuousAt h1
    exact (h2.continuousWithinAt.clm_apply (hζ.neck_cont x hx p hp)).congr (fun q hq => fieldGlue_neck ζ hx hq.1)
      (fieldGlue_neck ζ hx hp.1)
  symm x hx p hp := by
    have hx' : a (nodeOf (partner x)) ≠ 0 := by rwa [nodeOf_partner]
    have hq : lenAt a x - p.1 ∈ Icc 0 (lenAt a (partner x)) := by
      rw [lenAt_partner]; exact ⟨sub_nonneg.2 hp.2, sub_le_self _ hp.1⟩
    have e1 := glueU_partner (A := A) (a := a) hβ x ((lenAt a x, glTwist (a (nodeOf x))) - p)
    have e2 := glueH_partner (A := A) (a := a) hβ η x ((lenAt a x, glTwist (a (nodeOf x))) - p)
    rw [sub_sub_cancel] at e1 e2
    rw [fieldGlue_neck ζ hx hp, fieldGlue_neck ζ hx' hq, hζ.symm x hx p hp, (neckQ_partner (A := A) hm x).2, map_neg]
    exact congrArg (fun z => -(B.read (A.neckQ x) z (ζ.2 x p))) (Prod.ext e1 e2)
  boundary x hx t := by
    have hR := four_lt_lenAt ha hx
    have hc := neckPt_zero_mem_glueCore (a := a) hA x t
    have hb : βa β (lenAt a x) 0 = 1 := Neck.βa_one hβ (by linarith)
    have e1 : A.glueU β a x (0, t) = A.neckU x (0, t) := by simp [glueU, glueVal, hb]
    have e2 : A.glueH β a η x (0, t) = A.nv η x (0, t) := by simp [glueH, glueVal, hb]
    rw [fieldGlue_neck ζ hx (p := (0, t)) ⟨le_rfl, by linarith⟩, e1, e2, hζ.boundary x hx,
      formVal_field (B := B) (η := η) (ξ := ζ.1) le_rfl (fieldGlue_core ζ hc)]
  core_supp z hz := if_neg hz
  neck_supp x p hp := if_neg hp

end Glued


/-! ## 2. The solution of the two equations -/

lemma fieldGlue_add (ζ ζ' : Form E X × (nodalPts X → ℝ × ℝ → E)) :
    A.fieldGlue B β a η (ζ + ζ') = A.fieldGlue B β a η ζ + A.fieldGlue B β a η ζ' := by
  refine Prod.ext (funext fun z => ?_) (funext fun x => funext fun p => ?_)
  · simp only [fieldGlue, Prod.fst_add, Pi.add_apply]; split_ifs <;> simp [ContinuousLinearMap.comp_add]
  · simp only [fieldGlue, Prod.snd_add, Pi.add_apply]; split_ifs <;> simp

lemma fieldGlue_smul (c : ℝ) (ζ : Form E X × (nodalPts X → ℝ × ℝ → E)) :
    A.fieldGlue B β a η (c • ζ) = c • A.fieldGlue B β a η ζ := by
  refine Prod.ext (funext fun z => ?_) (funext fun x => funext fun p => ?_)
  · simp only [fieldGlue, Prod.smul_fst, Pi.smul_apply]; split_ifs <;> simp
  · simp only [fieldGlue, Prod.smul_snd, Pi.smul_apply]; split_ifs <;> simp

lemma fieldForm_add (hA : A.DisjointNecks) (ξ ξ' : Form E X) :
    A.fieldForm B β a η hu (ξ + ξ') = A.fieldForm B β a η hu ξ + A.fieldForm B β a η hu ξ' := by
  have e : A.hatAntiGlue β a (ξ + ξ') = fun x p => A.hatAntiGlue β a ξ x p + A.hatAntiGlue β a ξ' x p := by
    funext x p; rw [hatAntiGlue_add]
  rw [fieldForm, fieldForm, fieldForm, map_add, fieldGlue_add, hatUnglue_add hA, e, hatCap_add hA]
  abel

lemma fieldForm_smul (hA : A.DisjointNecks) (c : ℝ) (ξ : Form E X) :
    A.fieldForm B β a η hu (c • ξ) = c • A.fieldForm B β a η hu ξ := by
  have e : A.hatAntiGlue β a (c • ξ) = fun x p => c • A.hatAntiGlue β a ξ x p := by
    funext x p
    simp only [hatAntiGlue, antiVal, formVal_smul]; module
  rw [fieldForm, fieldForm, map_smul, fieldGlue_smul, hatUnglue_smul hA, e, hatCap_smul hA, smul_add]

/-- On the core `ξ' = B ∘ ξ`. -/
lemma fieldForm_core (ξ : Form E X) {z : X.S} (hz : z ∈ A.glueCore a) :
    A.fieldForm B β a η hu ξ z = (B.map (vecAt u η z)).comp (ξ z) := by
  rw [fieldForm, Pi.add_apply, hatCap_core _ hz, add_zero, hatUnglue_core _ hz, fieldGlue_core _ hz, hatTotalGlue_core hz]

section Solution

variable {d : ℝ} (hd : 0 ≤ d) (hd' : d < 2 * Real.pi) (hη : SecClass 3 d u η) (hS : A.IsSeparated)
  (hA : A.DisjointNecks) (hβ : IsCutoff β) (ha : ∀ n, ‖a n‖ < 1 / 2)
  (hm : ∀ x y, s(x, y) ∈ X.nodes → u x = u y) (hO : ∀ z, vecAt u η z ∈ B.dom)
  (hN : ∀ x, a (nodeOf x) ≠ 0 → ∀ p : ℝ × ℝ, p.1 ∈ Icc 0 (lenAt a x) →
    (A.glueU β a x p, A.glueH β a η x p) ∈ B.readDom (A.neckQ x))
  {ξ : Form E X} (hξ : IsForm (ComplexAlong.of J hu) ξ)

include hd hd' hη hS hA hβ ha hm hO hN hξ

lemma isGluedForm_fieldGlue_hat :
    A.IsGluedForm (ComplexAlong.of J hu) a (A.fieldGlue B β a η (A.hatTotalGlue β a ξ)) :=
  isGluedForm_fieldGlue hu hd hd' hη hS hA hβ ha hm hO hN (isGluedForm_hatTotalGlue hβ hA ha hu hS hξ)

/-- **`ξ'` is a continuous `(0,1)`-form.** -/
theorem isForm_fieldForm : IsForm (ComplexAlong.of J hu) (A.fieldForm B β a η hu ξ) :=
  (isForm_hatUnglue hA ha hβ (isGluedForm_fieldGlue_hat hu hd hd' hη hS hA hβ ha hm hO hN hξ) hu.continuous).add hu
    (isForm_hatCap_of_continuous hA hβ ha (hatAntiGlue_add_one ξ) fun _x hx _ hp =>
      continuousAt_hatAntiGlue hu hS hβ ha hξ hx hp)

/-- **The first equation**: `⊕̂_a(ξ') = B ∘ ⊕̂_a(ξ)`. -/
theorem hatTotalGlue_fieldForm : A.hatTotalGlue β a (A.fieldForm B β a η hu ξ) =
    A.fieldGlue B β a η (A.hatTotalGlue β a ξ) := by
  rw [fieldForm, map_add, hatTotalGlue_hatUnglue hA ha hβ
    (isGluedForm_fieldGlue_hat hu hd hd' hη hS hA hβ ha hm hO hN hξ),
    hatTotalGlue_hatCap hA ha hβ (hatAntiGlue_add_one ξ) (hatAntiGlue_partner hβ ξ), add_zero]

/-- **The second equation**: `⊖̂_a(ξ') = ⊖̂_a(ξ)`. -/
theorem hatAntiGlue_fieldForm {σ : ℝ} {T : Set X.S} (hD : A.DeepNecks σ T) (hs : SmallFor σ a) {x : nodalPts X}
    (hx : a (nodeOf x) ≠ 0) (p : ℝ × ℝ) : A.hatAntiGlue β a (A.fieldForm B β a η hu ξ) x p =
      A.hatAntiGlue β a ξ x p := by
  have h := isGluedForm_fieldGlue_hat hu hd hd' hη hS hA hβ ha hm hO hN hξ
  have h1 := (projForm_eq_self_iff_antiGlue hA hβ hD hs (isForm_hatUnglue hA ha hβ h hu.continuous)).1
    (projForm_hatUnglue hA hβ h hD hs hu.continuous) x hx p
  rw [fieldForm, hatAntiGlue_add, h1, zero_add, hatAntiGlue_hatCap hA ha hβ (hatAntiGlue_add_one ξ) (hatAntiGlue_partner hβ ξ) hx]

/-- **`ρ_a ξ' = ξ'` if `ρ_a ξ = ξ`.** -/
theorem projForm_fieldForm {σ : ℝ} {T : Set X.S} (hD : A.DeepNecks σ T) (hs : SmallFor σ a)
    (h : A.projForm (ComplexAlong.of J hu) β a ξ = ξ) :
    A.projForm (ComplexAlong.of J hu) β a (A.fieldForm B β a η hu ξ) = A.fieldForm B β a η hu ξ := by
  refine (projForm_eq_self_iff_antiGlue hA hβ hD hs (isForm_fieldForm hu hd hd' hη hS hA hβ ha hm hO hN hξ)).2
    fun x hx p => ?_
  rw [hatAntiGlue_fieldForm hu hd hd' hη hS hA hβ ha hm hO hN hξ hD hs hx,
    (projForm_eq_self_iff_antiGlue hA hβ hD hs hξ).1 h x hx p]

/-- **The values of `ξ'` on a neck.** -/
theorem formVal_fieldForm {x : nodalPts X} (hx : a (nodeOf x) ≠ 0) {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    A.formVal (A.fieldForm B β a η hu ξ) x p =
      F3 (βa β (lenAt a x) p.1) • B.read (A.neckQ x) (A.glueU β a x p, A.glueH β a η x p)
        (glueVal β (lenAt a x) (glTwist (a (nodeOf x))) (A.formVal ξ x) (fun q => -A.formVal ξ (partner x) q) p) -
      F4 (βa β (lenAt a x) p.1) • A.hatAntiGlue β a ξ x p := by
  have h := isGluedForm_fieldGlue_hat hu hd hd' hη hS hA hβ ha hm hO hN hξ
  have hR := four_lt_lenAt ha hx
  rw [fieldForm, formVal_add, formVal_hatUnglue hA ha hβ h hx hp, formVal_hatCap hA ha hβ (hatAntiGlue_add_one ξ) hx hp, ← sub_eq_add_neg,
    hatUnglueNeck, unglueVal, smul_zero, zero_add]
  refine congrArg (· - _) ?_
  rcases le_or_gt p.1 (lenAt a x) with h1 | h1
  · rw [stripExt_of_mem ⟨hp, h1⟩, fieldGlue_neck _ hx ⟨hp, h1⟩, hatTotalGlue_neck hx ⟨hp, h1⟩]
  · rw [Neck.βa_zero hβ (by linarith), Neck.F3_zero, zero_smul, zero_smul]

/-- **On the discs of the atlas `ξ' = B ∘ ξ`.** -/
theorem fieldForm_disc {σ : ℝ} {T : Set X.S} (hD : A.DeepNecks σ T) (hs : SmallFor σ a) (i : A.ι) {p : ℝ × ℝ}
    (hp : discCut p ≠ 0) : A.fieldForm B β a η hu ξ (A.discPt i p) =
      (B.map (vecAt u η (A.discPt i p))).comp (ξ (A.discPt i p)) := by
  by_cases hz : A.discPt i p ∈ A.glueCore a
  · exact fieldForm_core hu ξ hz
  simp only [glueCore, mem_ofPred_eq, not_forall, not_not] at hz
  obtain ⟨x, hx, hzx⟩ := hz
  have hne : A.discPt i p ≠ x.1 := fun e => hD.disc i p x hp (e ▸ self_mem_deep x σ)
  obtain ⟨hw, h0, hpt⟩ := polar_of_mem_deep (openDisc_subset x hzx) hne
  have hlt : (logE (A.neck x (A.discPt i p))).1 < σ := by
    by_contra hge
    exact hD.disc i p x hp (by rw [← hpt]; exact (neckPt_mem_deep h0).2 (not_lt.1 hge))
  have hs' := (hs (nodeOf x)).2 hx
  change σ + 1 ≤ lenAt a x / 2 at hs'
  have hzn : A.discPt i p ∉ nodalPts X := by rw [← hpt]; exact neckPt_off hS h0
  let ζ : Form E X := fun z => (B.map (vecAt u η z)).comp (ξ z)
  change A.fieldForm B β a η hu ξ (A.discPt i p) = ζ (A.discPt i p)
  refine eq_of_nval (JJ := ComplexAlong.of J hu) hzx.1 hne
    ((isForm_fieldForm hu hd hd' hη hS hA hβ ha hm hO hN hξ).anti _ hzn) (fun v => ?_) ?_
  · change B.map (vecAt u η _) (ξ _ (X.j.J _ v)) = -(J.J (u _) (B.map (vecAt u η _) (ξ _ v)))
    have h1 : ξ (A.discPt i p) (X.j.J _ v) = -(J.J (u _) (ξ _ v)) := hξ.anti _ hzn v
    rw [h1, map_neg]
    exact congrArg Neg.neg (B.comm _ (hO _) _)
  · have hb : βa β (lenAt a x) (logE (A.neck x (A.discPt i p))).1 = 1 := Neck.βa_one hβ (by linarith)
    rw [nval_eq (openDisc_subset x hzx) hne, nval_eq (openDisc_subset x hzx) hne,
      formVal_fieldForm hu hd hd' hη hS hA hβ ha hm hO hN hξ hx h0,
      formVal_field (B := B) (η := η) (ξ := ξ) (ζ := ζ) h0 rfl]
    simp [glueU, glueH, glueVal, hb, F3, F4]

end Solution

end HolAtlas

end GWMemoir.General
