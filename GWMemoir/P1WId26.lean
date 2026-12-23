import GWMemoir.P1WId25

/-!
# The bundle `W → Z` is the bundle of the `(0,1)`-forms of class `(2, δ₀)`, with its section

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2–1.3 (pp. 7–8), Theorem
1.10, Section 4 and Theorem 1.12, for `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

* **`p1wi_db_all`**: at every point of every chart the form `∂̄_J u`, with the value `0` at the
  nodal points, is of class `(2, δ₀)`;
* **`p1wi_nul_all`**: the vectors of the fibres do not see the values at the nodal points;
* **`p1wi_fibre_dbar`**: the form of the value `∂̄_J[α] ∈ W_α` of the section is `∂̄_J u` off the
  nodal points;
* **`p1wi_bundle`**: the points of `W` are the classes `[α, ξ]`, `ξ` a `(0,1)`-form of class
  `(2, δ₀)` along the object `α` of `Z`; this bijection covers the identity of `Z`, is linear on
  the fibres and carries the section to `[α, ∂̄_J α]`;
* **`p1wi_theorem_1_12_forms`**: Theorem 1.12 with the value `1` on a model with these properties.

## Readings

* The memoir's forms are given by classes of `H²`; here a form is its continuous representative.  A
  form of class `(2, δ₀)` in the coordinates `(s, t)` need not have a limit at a nodal point, so
  continuity is asked for off the nodal points, and the value at the nodal points is set to `0`.
* Over a gluing parameter `a ≠ 0` the fibre of `W` is the splicing core `{v | ρ_a v = v}`; the
  bijection is onto all forms of class `(2, δ₀)` along the glued map.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass

noncomputable section

namespace GWMemoir

/-! ## 1. The points of the charts -/

lemma p1wiSph_two : P1WiSph twoSpheres := ⟨_, p1wiTc, p1wiTc_comps, p1wiTc_J⟩

lemma p1wiSph_chain : P1WiSph chain3.X :=
  ⟨_, NTSph.comp chain3.k, p1wiComps_comp chain3.k, NTSph.ntJ_comp chain3.k⟩

lemma p1wi_sph_nodal (x : sphere3.S) : x ∉ sphere3.nodalPts := by
  rintro ⟨q, hq, -⟩; exact absurd hq (notMem_empty q)

section All

variable {F : P1FinFam} (H : P1fbIn F) (hH : P1bvgHemi F.D)

include hH in
/-- **At every point of every chart the section is of class `(2, δ₀)`.** -/
theorem p1wi_db_all (i) (x : (p1gbΨ F.D H.trans H.h322 i).O) : P1WiDb (p1bz7Ob F.D i x) := by
  have hd : 0 ≤ F.D.d := p1wi_d_nonneg F.D
  match i, x with
  | .sm, x => exact .of_comps hd ⟨Unit, fun _ => id, p1wiComps_id, fun _ _ => rfl⟩
  | .N s j, x =>
    by_cases h0 : x.down.1.1 = 0
    · refine .of_comps hd ?_
      have e : p1bz7Ob F.D (.N s j) x = _ := p1bz_obj_zero H.trans H.h322 s j x h0
      exact e.symm ▸ p1wiSph_two
    · obtain ⟨χ, -, p, A, -, φ, -⟩ := p1bvg_near_N H.trans H.h322 F.hrN hH x h0
      exact .of_iso hd φ
  | .T j, x =>
    by_cases h0 : x.down.1.1.2 p1nbJ = 0
    · refine .of_comps hd ?_
      have h : P1WiSph (p1bz13ObT H.trans H.h322 j x).dom := by
        rw [p1bx24_ob0 H.trans H.h322 h0]; exact p1wiSph_two
      exact h
    · obtain ⟨χ, -, p, A, -, φ, -⟩ := p1bvg_near_T (TF := F.TF) H.trans H.h322 F.hrT hH x h0
      exact .of_iso hd φ
  | .C s j, x =>
    have key : P1WiSph (p1bz13ObC H.trans H.h322 s j x).dom →
        P1WiDb (p1bz7Ob F.D (.C s j) x) := fun h => .of_comps hd h
    by_cases h1 : x.down.1.1.1 = 0 <;> by_cases h2 : x.down.1.1.2 = 0
    · refine key ?_
      rw [show p1bz13ObC H.trans H.h322 s j x = p1bucOb00 (x := x) from
        p1CObj_of_00 _ _ _ h1 h2]
      exact p1wiSph_chain
    · refine key ?_
      rw [show p1bz13ObC H.trans H.h322 s j x = p1bwtOb01 H.trans H.h322 h2 from
        p1CObj_of_01 _ _ _ h1 h2]
      exact p1wiSph_two
    · refine key ?_
      rw [show p1bz13ObC H.trans H.h322 s j x = p1bucOb10 (x := x) h1 from
        p1CObj_of_10 _ _ _ h1 h2]
      exact p1wiSph_two
    · obtain ⟨χ, -, p, A, -, φ, -⟩ := p1bvg_near_C F.CF H.trans H.h322 F.hrC hH x h1 h2
      exact .of_iso hd φ

end All

section Nul

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} (NF : P1GBNFit D) (TF : P1GBTFit D)
  (CF : P1GBCFit D) (In : P1G2TransIn D) (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))

theorem p1wi_nul_N0 (s : Fin 3) (j : Fin nN) (x : (p1gbΨ D In h322 (.N s j)).O)
    (ha0 : x.down.1.1 = 0) (hr : ‖x.down.1.2‖ < p1bzRadF NF) :
    P1WiNul (p1bz7Ob D (.N s j) x).dom (p1bz10N0 NF In h322 s j x ha0 hr).Rep := by
  obtain ⟨P, e, hP, hPr⟩ := p1by_rep_zero NF In h322 s j x ha0 hr
  rw [hP]
  refine p1wi_nul_cast (p1bz_obj_zero In h322 s j x ha0) e P ?_
  set η := ntKEta NF.C (p1gb10ι NF 0 x.down.1.2) with hη
  have hu : (p1byOb0 In h322 s j x).u = (p1MobAut (D.cN s j)).φ ∘ ntExp ntCentre2 NF.C.L η := by
    have h1 : ntExp ntCentre2 NF.C.L η = p1NPre p1NLoc η :=
      (ntbg_exp_two NF.C η).trans (by rw [NF.hL])
    rw [h1]
    change p1NMap0 p1NLoc (D.cN s j)
      (p1NEta D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN x.down.1.2) = _
    rw [p1bz_kEta NF]
    rfl
  have h2 := p1wi_nul_tree NF.C η (p1MobAut (D.cN s j))
    (fun v : (p1gb10B NF In h322 s j).rep.L x => v.1.down)
    (Rep := fun v ζ => P1byRepZ NF (D.cN s j) x.down.1.2 v.1.down ζ) fun v ζ => by
      have e : ∀ z, (p1MobAut (D.cN s j)).φ (NF.C.L.ex ⟨ntCentre2.fold z, η z⟩) =
          p1nnU0 (hA := D.hA) (hD := D.hDN) (D.cN s j) x.down.1.2 z := fun z =>
        (congrFun hu z).symm
      simp only [e]
      exact Iff.rfl
  exact p1wi_nul_set (X := twoSpheres) _ _ _ (p1wi_nul_two (h2.congr fun v ζ => (hPr v ζ).symm))

theorem p1wi_nul_T0 {j : Fin nT} (hrT : D.rT j ≤ p1bwTRad TF) (x : (p1gbΨ D In h322 (.T j)).O)
    (ha0 : x.down.1.1.2 p1nbJ = 0) :
    P1WiNul (p1bz7Ob D (.T j) x).dom (p1bz13T TF In h322 j hrT x).Rep := by
  have hu := p1bw_map0 D.CT D.hle TF.hL (D.cT j) x.down.1.2
  have h2 := p1wi_nul_tree D.CT (ntKEta D.CT x.down.1.2) (p1MobAut (D.cT j))
    (fun v : (p1bcTB TF In h322 j).rep.L x => v.1.down)
    (Rep := (p1bz13T0 TF In h322 j hrT x ha0).Rep) fun v ζ =>
      p1bx24_rep0 TF In h322 hrT x ha0 v ζ
  refine P1WiNul.congr ?_ fun v ζ => (p1bx24_T_eq TF In h322 hrT ha0 v ζ).symm
  rw [p1bx24TP_eq]
  exact p1wi_nul_obj0 _ _ _ _ (p1bx24_ob0 In h322 ha0) hu (p1bz13T0 TF In h322 j hrT x ha0)
    (p1TripObj_forget_stable _ _ _) h2

theorem p1wi_nul_C0 (s : Fin 3) (j : Fin nC) (hrC : D.rC s j ≤ p1bwCRad D)
    (x : (p1gbΨ D In h322 (.C s j)).O) (h0 : x.down.1.1 = 0) :
    P1WiNul (p1bz7Ob D (.C s j) x).dom (p1bz13C0 CF In h322 s j hrC x h0).Rep := by
  have H := (p1bwRad_spec D.CC ntNodeDiscs_centre3 p1bcC_capBall
    ((p1bwC_norm_lt In h322 s j x).trans_le hrC)).1
  set η := ntKEta D.CC x.down.1.2 with hη
  have h2 := p1wi_nul_tree D.CC η (p1MobAut (D.κC s j))
    (fun v : (p1bcCB CF In h322 s j).rep.L x => v.1.down)
    (Rep := (p1bz13C00 CF In h322 s j hrC x h0).Rep) fun v ζ => by
      have hK := fun z : chain3.X.S => Classical.choose_spec
        (p1bz10_tr (p1MobAut (D.κC s j)) D.CC.L (ntCentre3.fold z) (η z) (H.unit z))
      refine and_congr Iff.rfl ⟨fun h Ki h1 h2 => ?_, fun h => ?_⟩
      · have e : Ki = fun z => Classical.choose (p1bz10_tr (p1MobAut (D.κC s j)) D.CC.L
            (ntCentre3.fold z) (η z) (H.unit z)) :=
          funext fun z => p1by_inv_unique (h2 z) (hK z).1
        rw [e]; exact h
      · exact h _ (fun z => (hK z).1) fun z => (hK z).2
  exact p1wi_nul_forget (X := (p1bz13ObC In h322 s j x).dom) _
    (p1wi_nul_eq (p1CObj_of_00 _ _ _ (congrArg Prod.fst h0) (congrArg Prod.snd h0)) _
      (p1wi_nul_forget (X := chain3.X) (Function.Embedding.refl _) h2))

variable (s : Fin 3) (j : Fin nC) (hrC : ∀ s j, D.rC s j ≤ p1bw12Rad D)
  (x : (p1gbΨ D In h322 (.C s j)).O)

theorem p1wi_nul_C10 (h1 : x.down.1.1.1 ≠ 0) (h2 : x.down.1.1.2 = 0) :
    P1WiNul (p1bz7Ob D (.C s j) x).dom (p1bz13Eq (p1buc16_ob10 In h322 x h1 h2)
      (p1bz13Map (p1buc16_u10 In h322 x h1) (p1bucCP10 CF In h322 hrC x h1 h2))).Rep := by
  have hd := p1bw11_data CF In h322 s j x
  have hr := p1by_regC In h322 hrC s j x
  have ha : x.down.1.1.1 ∈ t4kΛ := ⟨h1, p1by_half In h322 s j x p1ccrMG⟩
  have h3 := p1wi_nul_glu
    (p1byA10 D.hL D.hC1 p1bcC_capBall hd.1 hd.2.1 hd.2.2 hr.1 (p1by_half In h322 s j x) hr.2 h1 h2)
    (p1wi_B10_add _ ha) (fun _ hν => p1wi_B10_nul _ ha hν)
    (p1MobAut (D.κC s j)) (p1wiRdC CF In h322 s j x)
    (Rep := (p1bucCP10 CF In h322 hrC x h1 h2).Rep) fun v ζ => Iff.rfl
  have h4 : P1WiNul (p1bucOb10 (x := x) h1).dom (p1bucCP10 CF In h322 hrC x h1 h2).Rep := h3
  exact p1wi_nul_forget (X := (p1bz13ObC In h322 s j x).dom) _
    (p1wi_nul_eqmap (p1buc16_ob10 In h322 x h1 h2) (p1buc16_u10 In h322 x h1) _ h4)

theorem p1wi_nul_C01 (h1 : x.down.1.1.1 = 0) (h2 : x.down.1.1.2 ≠ 0) :
    P1WiNul (p1bz7Ob D (.C s j) x).dom (p1byAt01 CF In h322 hrC s j x h1 h2).Rep := by
  have hd := p1bw11_data CF In h322 s j x
  have hr := p1by_regC In h322 hrC s j x
  have ha : x.down.1.1.2 ∈ t4kΛ := ⟨h2, p1by_half In h322 s j x p1ccrGG⟩
  have h3 := p1wi_nul_glu
    (p1byA01 D.hL D.hC1 p1bcC_capBall hd.1 hd.2.1 hd.2.2 hr.1 (p1by_half In h322 s j x) hr.2 h1 h2)
    (p1wi_B01_add _ ha) (fun _ hν => p1wi_B01_nul _ ha hν)
    (p1MobAut (D.κC s j)) (p1wiRdC CF In h322 s j x)
    (Rep := (p1bwtCP01 CF In h322 hrC h1 h2).Rep) fun v ζ => Iff.rfl
  exact p1wi_nul_forget (X := (p1bz13ObC In h322 s j x).dom) _
    (p1wi_nul_eq (p1CObj_of_01 _ _ _ h1 h2) _ (p1wi_nul_map (p1bwtCP01_u In h322 h2)
      (p1bwtCP01 CF In h322 hrC h1 h2) (p1wi_nul_set (X := twoSpheres) _ _ _ h3)))

end Nul

section NulAll

variable {F : P1FinFam} (H : P1fbIn F) (hH : P1bvgHemi F.D)

include hH in
/-- **At every point of every chart** the relation "`v` represents `ζ`" does not see the values of
`ζ` at the nodal points. -/
theorem p1wi_nul_all (i) (x : (p1gbΨ F.D H.trans H.h322 i).O) :
    P1WiNul (p1bz7Ob F.D i x).dom ((p1wiReal H).Rep i x) := by
  have hg : ∀ {α : StableMap omS2 3 3 F.D.d}, α.dom.Iso sphere3 → ∀ x, x ∉ α.dom.nodalPts :=
    fun φ x hx => p1wi_sph_nodal _ ((p1wi_nodal_iso φ x).2 hx)
  match i, x with
  | .sm, x => exact p1wi_nul_smooth (fun y => p1wi_sph_nodal y) _
  | .N s j, x =>
    by_cases h0 : x.down.1.1 = 0
    · have h1 := p1wi_nul_N0 F.NF H.trans H.h322 s j x h0 (by
          have h := ((p1gb10_mem_iff F.NF (F.D.rN s j) x.down.1).1 x.down.2).2
          have h' : ‖(p1gb10L F.NF x.down.1).2‖ < F.D.rN s j := h
          rw [← p1bz_norm F.NF]
          exact h'.trans_le (F.hrN s j))
      have e : p1bz12N F.NF H.trans H.h322 s j (F.hrN s j) x = _ := dif_pos h0
      exact h1.congr fun v ζ => by
        change _ ↔ (p1bz12N F.NF H.trans H.h322 s j (F.hrN s j) x).Rep v ζ
        rw [e]
    · obtain ⟨χ, -, p, A, -, φ, -⟩ := p1bvg_near_N H.trans H.h322 F.hrN hH x h0
      exact p1wi_nul_smooth (hg φ) _
  | .T j, x =>
    by_cases h0 : x.down.1.1.2 p1nbJ = 0
    · exact p1wi_nul_T0 F.TF H.trans H.h322 (F.hrT j) x h0
    · obtain ⟨χ, -, p, A, -, φ, -⟩ := p1bvg_near_T (TF := F.TF) H.trans H.h322 F.hrT hH x h0
      exact p1wi_nul_smooth (hg φ) _
  | .C s j, x =>
    by_cases h1 : x.down.1.1.1 = 0 <;> by_cases h2 : x.down.1.1.2 = 0
    · have h0 : x.down.1.1 = 0 := Prod.ext h1 h2
      have h3 := p1wi_nul_C0 F.CF H.trans H.h322 s j
        ((F.hrC s j).trans (p1bw12Rad_le_C F.D)) x h0
      have e : p1bz13At F.CF H.trans H.h322 F.hrN F.hrT F.hrC
          (p1byCor F.CF H.trans H.h322 F.hrC) (.C s j) x = _ := dif_pos h0
      exact h3.congr fun v ζ => by
        change _ ↔ (p1bz13At F.CF H.trans H.h322 F.hrN F.hrT F.hrC
          (p1byCor F.CF H.trans H.h322 F.hrC) (.C s j) x).Rep v ζ
        rw [e]
    · exact (p1wi_nul_C01 F.CF H.trans H.h322 s j F.hrC x h1 h2).congr fun v ζ =>
        (p1bwtC_rep_01 F.CF H.trans H.h322 F.hrC h1 h2 F.hrN F.hrT).symm
    · refine (p1wi_nul_C10 F.CF H.trans H.h322 s j F.hrC x h1 h2).congr fun v ζ => ?_
      exact (p1buc16_rep10 F.CF H.trans H.h322 F.hrC F.hrN F.hrT h1 h2).symm
    · obtain ⟨χ, -, p, A, -, φ, -⟩ := p1bvg_near_C F.CF H.trans H.h322 F.hrC hH x h1 h2
      exact p1wi_nul_smooth (hg φ) _

end NulAll

/-! ## 2. The section -/

section Sec

variable {M : P1fbModel} (hH : P1bvgHemi M.F.D)

/-- **The section `∂̄_J` at the object `α`**: the form `∂̄_J u` along the map `u` of `α` off the
nodal points, with the value `0` at the nodal points. -/
def p1wiSec (α : P1WiObj M) : Form E2 (p1wiMap M α).dom :=
  p1wiOff (p1wiMap M α).dom ((p1wiMap M α).dbar jStd)

include hH in
/-- **The section takes values in the forms of class `(2, δ₀)`.** -/
theorem p1wi_sec_class (α : P1WiObj M) :
    P1WiClass (p1wiMap M α).dom (p1wiMap M α).u M.F.D.d (p1wiSec α) := by
  obtain ⟨i, x, rfl⟩ := p1wi_cov M α
  exact p1wi_db_all M.tr hH i x

include hH in
/-- **The value of the section at `α` represents this form.** -/
theorem p1wi_sec_rep (α : P1WiObj M) : P1WiRepAt M α (p1wiDbar M α) (p1wiSec α) := by
  obtain ⟨i, x, f, h⟩ := p1wi_dbar_rep M α
  refine ⟨i, x, f, ?_⟩
  have h1 := p1wi_nul_all M.tr hH i x _ _ h
  have e1 : f.symm.φ.pullbackForm ((p1wiMap M α).dbar jStd) =
      (p1bz7Ob M.F.D i x).dbar jStd := f.symm.pullbackForm_dbar jStd
  have e2 : f.symm.φ.pullbackForm (p1wiSec α) =
      p1wiOff (p1bz7Ob M.F.D i x).dom ((p1bz7Ob M.F.D i x).dbar jStd) := p1wi_off_iso f
  rw [e2, ← e1]
  exact h1

/-- **The form of the value of the section is `∂̄_J u`.** -/
theorem p1wi_fibre_dbar (h : P1WiForms M) (α : P1WiObj M) :
    ((p1wi_full hH).fibre α (p1wiDbar M α)).1 = p1wiSec α :=
  congrArg Subtype.val (((p1wi_full hH).rep_iff h α _
    ⟨p1wiSec α, (p1wi_mem_fib hH α _).2 (p1wi_sec_class hH α)⟩).1 (p1wi_sec_rep hH α))

end Sec

/-! ## 3. The bundle -/

/-- **`W → Z` is the bundle of the `(0,1)`-forms of class `(2, δ₀)`** (memoir §1.2–1.3), for a
model `M`: with `S(α)` the linear space of the forms of class `(2, δ₀)` along the object `α`, there
are linear isomorphisms `W_α ≃ S(α)`, natural for the isomorphisms of stable maps, and a bijection
of the points of `W` with the classes `[α, ξ]`, `ξ ∈ S(α)`, given by them on the fibres; it covers
the identity of `Z` and carries the section to `[α, ∂̄_J α]`. -/
def P1WiMemoir (M : P1fbModel) : Prop :=
  (∀ (α : P1WiObj M) (ζ : Form E2 (p1wiMap M α).dom), ζ ∈ p1wiFib (p1wiMap M α) ↔
    P1WiClass (p1wiMap M α).dom (p1wiMap M α).u M.F.D.d ζ) ∧
  ∃ (φ : ∀ α : P1WiObj M, P1WiFibre M α ≃ₗ[ℝ] p1wiFib (p1wiMap M α))
    (Φ : M.WPt ≃ Quotient (p1wiSetoid M p1wiFib)),
    (∀ α v ζ, P1WiRepAt M α v ζ.1 ↔ φ α v = ζ) ∧
    (∀ α β (f : (p1wiMap M α).Iso (p1wiMap M β)) v,
      (φ β (p1wiTH M α β v)).1 = f.symm.φ.pullbackForm (φ α v).1) ∧
    (∀ α v, Φ (p1wiPt M α v) = Quotient.mk (p1wiSetoid M p1wiFib) ⟨α, φ α v⟩) ∧
    (∀ z α ξ, Φ z = Quotient.mk (p1wiSetoid M p1wiFib) ⟨α, ξ⟩ →
      (mbMu (p1gb_hcov M.F.D M.tr.trans M.tr.h322) M.T).proj.orbitMap z = p1wiZPt M α) ∧
    (∀ α, (φ α (p1wiDbar M α)).1 = p1wiSec α)

/-- **The bundle of the forms**, for every model with transitions given by the pull-back of forms
on a family satisfying `P1bvgHemi`. -/
theorem p1wi_bundle {M : P1fbModel} (h : P1WiForms M) (hH : P1bvgHemi M.F.D) : P1WiMemoir M :=
  ⟨p1wi_mem_fib hH, (p1wi_full hH).fibre, (p1wi_full hH).points h,
    fun α v ζ => (p1wi_full hH).rep_iff h α v ζ,
    fun _ _ f v => (p1wi_full hH).fibre_iso h f v, fun α v => (p1wi_full hH).points_pt h α v,
    fun z α ξ hz => (p1wi_full hH).points_proj h z α ξ hz, fun α => p1wi_fibre_dbar hH h α⟩

/-- **Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])` with the value `1`, on the bundle of the `(0,1)`-forms
of class `(2, δ₀)`.**  The statement of `memoir_theorem_1_12_p1` for a model `M` whose bundle
`W → Z` is that of the memoir (`P1WiForms M`, `P1WiMemoir M`), on a family with any further
property `P` of small families. -/
theorem p1wi_theorem_1_12_forms {P : P1FinFam → Prop} (hP : P1faSmall P) (ρ : P1faSize) :
    ∃ (M : P1fbModel) (h : M.Oriented), P1faFit ρ M.F ∧ P M.F ∧ P1WiForms M ∧ P1WiMemoir M ∧
      (M.Z.boundary = ∅ ∧ M.dbar.1.HasCompactSolutionSet ∧ Index_4_6 (M.orient h) 6 ∧
      (∃ (n : M.WPt → ℝ) (U : Set M.ZPt), M.dbar.1.ControlsCompactness n U) ∧
      ∀ (n : M.WPt → ℝ) (U : Set M.ZPt), M.dbar.1.ControlsCompactness n U →
        (∃ P, M.Admissible h n U P) ∧ ∀ P, M.Admissible h n U P → ∀ D : P1DiscData,
          P.integral (ScMap.pullback M.ev 6 (p1Tau D)) = 1) ∧
      ∀ α : StableMap omS2 3 3 M.F.D.d, P1soSol α →
        ∃ β : (p1g2Cat M.F.D).Obj, Nonempty (α.Iso β.1) := by
  obtain ⟨M, h, h1, h2, h3, h4⟩ := p1wi_theorem_1_12 (hP.and p1bvg_small_hemi) ρ
  exact ⟨M, h, h1, h2.1, h3, p1wi_bundle h3 h2.2, h4⟩

end GWMemoir
