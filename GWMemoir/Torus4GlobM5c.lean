import GWMemoir.Torus4GlobM5b

/-!
# The splicing isomorphism at `a ≠ 0`: the inverse on every level, and its dependence on `a`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.49: the
total gluing `(⊕_a, ⊖_a)` is an sc-isomorphism, and `π_a = Φ_a⁻¹ ∘ (⊕_a, 0) ∘ Φ_a` is an
sc-smooth splicing in `a`, pp. 45–50), at the constant map from two spheres joined at a node, on
an atlas with the standard neck charts, the shifts `s₀ⱼ = 1` and the gluing charts, for
`0 < |a| < a₁` (`a₁ = saA1`, the parameter disk of `saSplicing` and of the nodal charts of the
four-point torus).

The splicing isomorphism `⊕_a : K_a → H³(S_a)` and its inverse `G ↦ t4mBlk G` are those of
`GWMemoir.Torus4GlobM4`.  The space `H³(S_a)` is read through `⊕_a` itself: a map of `S_a` is the
glued map of a section, and `(⊕_a|K_a)⁻¹ ∘ ⊕_a` is the projection `π_a` onto `K_a` along
`ker ⊕_a` (Memoir p. 50).  On the blocks this is the operator `t4mP a` of
`GWMemoir.Torus4GlobM5a`, defined on every level.

* **`t4m5_inv_eq`**: for `v` representing a continuous section `η` with matching nodal values,
  `π_a v = t4mBlk (⊕_a η)`, the inverse of the glued map;
* **`t4m_inv_lvl`**: on every level `m` the inverse is a continuous linear map
  `P : (blocks)_m → (blocks)_m` with `P v` representing `(⊕_a|K_a)⁻¹(⊕_a η)` and `P v = v` on
  `K_a`;
* **`t4mPOp_famC`**, `t4mPOp_isSc0`: `(a, v) ↦ π_a v` is continuous on `{|a| < 1/2} × (blocks)_m`
  for every `m` (`δ₀ > 0`), i.e. sc⁰ on `B_{1/2} ⊕ blocks`;
* **`t4mPOp_isScFam`**, `t4mPOp_isSck`: it is in the class `IsScFam n` for every `n`, hence sc^n
  on `B_{1/2} ⊕ blocks` for every `n`;
* `t4m_inv_lvl_witness`: an atlas and parameters with all the hypotheses.

**Reading.**  The joint statement holds in the topology of the pairs `(a, v)` on each level, not
in the operator norm: `a ↦ π_a` is not continuous into `L((blocks)_m)` (the plateaus and the
shifts by `R = φ(|a|)` move), which is the usual form of the sc⁰ dependence of a splicing.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.deprecated false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck

section Inv

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {q : E} {A : SectionAtlas (E := E) twoSpheres (fun _ => q)}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {β : ℝ → ℝ} (hβ : IsCutoff β)
  {a : ℂ} (ha0 : a ≠ 0) (hA : IsStdNeck A) (h1 : ∀ j, A.s0 j = 1) (hG : GlueCharts A)
  (haA : ‖a‖ < saA1 hG)

lemma t4m5_isContSection {η : Section E twoSpheres} (hc : Continuous η) :
    IsContSection (fun _ : twoSpheres.S => q) η := fun x => by
  simp only [t4m_tcc]
  exact hc.continuousAt

include hβ ha0 hA in
/-- The glued map of a represented continuous section is locally `H³` on `S²`. -/
lemma t4m5_G_hloc {ha : ‖a‖ < 1 / 2} {η : Section E twoSpheres} {v : (blocks A δ h0 hmono) 0}
    (hc : Continuous η) (hr : IsRep η v) (y : S2) :
    SobInvHloc 3 (nodeSec_G β a η) y :=
  t4m_G_hloc hβ ha0 ha (saGood_sobInvSec A hA (t4m5_isContSection hc) hr) y

include hβ ha0 hA h1 hG haA in
/-- **`π_a` is the inverse of the splicing isomorphism composed with `⊕_a`**: for `v`
representing a continuous section `η` with matching nodal values, `π_a v = t4mBlk (⊕_a η)`. -/
theorem t4m5_inv_eq {η : Section E twoSpheres} {v : (blocks A δ h0 hmono) 0}
    (hc : Continuous η) (hm : IsMatchingSection twoSpheres η) (hr : IsRep η v) :
    t4mP δ h0 hmono hβ hG a 0 v = t4mBlk δ h0 hmono hβ ha0 (saA1_half hG haA)
      (t4m5_G_hloc hβ ha0 hA (ha := saA1_half hG haA) hc hr) hA h1 := by
  have ha := saA1_half hG haA
  have hR := saA1_len hG ha0 haA
  set G := nodeSec_G β a η with hGdef
  have hGm := t4m5_G_hloc hβ ha0 hA (ha := ha) hc hr
  obtain ⟨-, hK', hc', hm', hr', hg'⟩ := t4mBlk_spec hβ ha0 ha hA h1 G hGm
  set v' := t4mBlk δ h0 hmono hβ ha0 ha hGm hA h1
  set η' := t4mEta β a G
  have e1 : η - η' = η + (-1 : ℝ) • η' := by rw [neg_one_smul, sub_eq_add_neg]
  have e2 : v - v' = v + (-1 : ℝ) • v' := by rw [neg_one_smul, sub_eq_add_neg]
  have hrd : IsRep (η - η') (v - v') := by rw [e1, e2]; exact hr.add (hr'.smul (-1))
  have hmd : IsMatchingSection twoSpheres (η - η') := by
    rw [e1]; exact t4m_isMatching_add hm (t4m_isMatching_smul (-1) hm')
  have hzd : nodeSec_G β a (η - η') = 0 := by
    rw [e1, t4m_G_add, t4m_G_smul, hg', neg_one_smul, add_neg_cancel]
  have hker := t4mP_ker hβ ha0 ha hA h1 hG hR hmd hrd hzd
  have hfix := t4mP_of_saK δ h0 hmono hβ hG ha0 ha hK'
  have e3 : v = (v - v') + v' := (sub_add_cancel v v').symm
  rw [e3, map_add, hker, hfix, zero_add]

include hβ ha0 hA h1 hG haA in
/-- **The inverse of the splicing isomorphism on every level** (`a ≠ 0`, `|a| < a₁`): there is a
continuous linear map `P` of the level-`m` blocks such that, for every `v` of level `m`
representing a continuous section `η` with matching nodal values, `P v` represents
`(⊕_a|K_a)⁻¹(⊕_a η) = t4mEta (⊕_a η)`, the section spliced from the glued map, and `P` is the
identity on `K_a`.  `P` is `π_a = t4mP a m`. -/
theorem t4m_inv_lvl (m : ℕ) :
    ∃ P : (blocks A δ h0 hmono) m →L[ℝ] (blocks A δ h0 hmono) m,
      (∀ (w : (blocks A δ h0 hmono) m) (η : Section E twoSpheres),
        IsRep η ((blocks A δ h0 hmono).toBase m w) → Continuous η →
          IsMatchingSection twoSpheres η →
            IsRep (t4mEta β a (nodeSec_G β a η)) ((blocks A δ h0 hmono).toBase m (P w))) ∧
      ∀ w : (blocks A δ h0 hmono) m, SaK A δ h0 hmono hβ a ((blocks A δ h0 hmono).toBase m w) →
        P w = w := by
  refine ⟨t4mP δ h0 hmono hβ hG a m, fun w η hr hc hm => ?_, fun w hK => ?_⟩
  · rw [t4mP_toBase, t4m5_inv_eq hβ ha0 hA h1 hG haA hc hm hr]
    exact t4mBlk_isRep hβ ha0 _ _ hA h1
  · apply (blocks A δ h0 hmono).toBase_injective m
    rw [t4mP_toBase]
    exact t4mP_of_saK δ h0 hmono hβ hG ha0 (saA1_half hG haA) hK

include hβ ha0 hA h1 hG haA in
/-- On a represented section, `P v` lies in `H^{3,δ₀}_c` and in the core `K_a`, and it is the
unique point of `K_a` whose representative glues to `⊕_a η`. -/
theorem t4m_inv_lvl_core (m : ℕ) (w : (blocks A δ h0 hmono) m) (η : Section E twoSpheres)
    (hr : IsRep η ((blocks A δ h0 hmono).toBase m w)) (hc : Continuous η)
    (hm : IsMatchingSection twoSpheres η) :
    (blocks A δ h0 hmono).toBase m (t4mP δ h0 hmono hβ hG a m w) ∈ sectionSpace A δ h0 hmono ∧
      SaK A δ h0 hmono hβ a ((blocks A δ h0 hmono).toBase m (t4mP δ h0 hmono hβ hG a m w)) ∧
      nodeSec_G β a (t4mEta β a (nodeSec_G β a η)) = nodeSec_G β a η := by
  rw [t4mP_toBase, t4m5_inv_eq hβ ha0 hA h1 hG haA hc hm hr]
  obtain ⟨hmem, hK, -, -, -, hg⟩ := t4mBlk_spec hβ ha0 (saA1_half hG haA) hA h1 _
    (t4m5_G_hloc hβ ha0 hA (ha := saA1_half hG haA) hc hr)
  exact ⟨hmem, hK, hg⟩

end Inv

/-! ## The dependence on `a` -/

section Fam

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {q : E} {A : SectionAtlas (E := E) twoSpheres (fun _ => q)}
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {β : ℝ → ℝ} (hβ : IsCutoff β)
  (hG : GlueCharts A)

local notation "B2" => ballπ (ContinuousLinearMap.id ℝ ℂ)

/-- The reinsertion `L_k` as an sc-operator. -/
def t4m5InsOp (k : Fin (Module.finrank ℝ E)) :
    ScOperator (Neck.scPair δ h0 hmono) (blocks A δ h0 hmono) where
  lvl n := saIns A δ h0 hmono (saSig_nonneg hG) n k
  incl_comm m x := saIns_incl δ h0 hmono (saSig_nonneg hG) k m x

/-- The node pair `P_k` as an sc-operator. -/
def t4m5PairOp (k : Fin (Module.finrank ℝ E)) :
    ScOperator (blocks A δ h0 hmono) (Neck.scPair δ h0 hmono) where
  lvl n := t4mPair δ h0 hmono n k
  incl_comm m v := t4mPair_incl δ h0 hmono m k v

/-- **`(a, v) ↦ π_a v` is continuous on `{|a| < 1/2} × (blocks)_m` for every `m`** (`δ₀ > 0`). -/
theorem t4mPOp_famC (hδ : 0 < δ 0) : FamC B2 (t4mPOp δ h0 hmono hβ hG) := fun m => by
  have hpi := Glue249.famC_piOp δ h0 hmono hβ hδ m
  have hP : ∀ k, Continuous fun p : ℂ × (blocks A δ h0 hmono) m =>
      t4mPair δ h0 hmono m k p.2 :=
    fun k => (t4mPair δ h0 hmono m k).continuous.comp continuous_snd
  have h : ContinuousOn (fun p : ℂ × (blocks A δ h0 hmono) m => p.2 +
      ∑ k, saIns A δ h0 hmono (saSig_nonneg hG) m k
        (Glue249.piOp δ h0 hmono hβ p.1 m (t4mPair δ h0 hmono m k p.2) -
          t4mPair δ h0 hmono m k p.2)) (B2 ×ˢ univ) := by
    refine continuous_snd.continuousOn.add (continuousOn_finsetSum _ fun k _ => ?_)
    refine (saIns A δ h0 hmono (saSig_nonneg hG) m k).continuous.comp_continuousOn ?_
    refine ContinuousOn.sub ?_ (hP k).continuousOn
    exact hpi.comp (continuous_fst.prodMk (hP k)).continuousOn fun p hp => ⟨hp.1, mem_univ _⟩
  refine h.congr fun p _ => ?_
  exact t4mP_apply δ h0 hmono hβ hG p.1 m p.2

/-- **`(a, v) ↦ π_a v` is sc⁰ on `B_{1/2} ⊕ blocks`** (`δ₀ > 0`). -/
theorem t4mPOp_isSc0 (hδ : 0 < δ 0) :
    IsSc0 ((ScBanach.const ℂ).prod (blocks A δ h0 hmono)) (blocks A δ h0 hmono)
      (famDom (blocks A δ h0 hmono) B2) (famMap (t4mPOp δ h0 hmono hβ hG)) :=
  isSc0_famMap (t4mPOp_famC δ h0 hmono hβ hG hδ)

/-- The partial sums `∑_{k ∈ s} L_k (π_a - id) P_k`. -/
def t4m5SumOp (s : Finset (Fin (Module.finrank ℝ E))) (a : ℂ) :
    ScOperator (blocks A δ h0 hmono) (blocks A δ h0 hmono) where
  lvl n := ∑ k ∈ s, (saIns A δ h0 hmono (saSig_nonneg hG) n k).comp
    ((Glue249.piOp δ h0 hmono hβ a n - ContinuousLinearMap.id ℝ _).comp (t4mPair δ h0 hmono n k))
  incl_comm m v := by
    rw [ContinuousLinearMap.sum_apply, ContinuousLinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.id_apply]
    rw [saIns_incl, map_sub, (Glue249.piOp δ h0 hmono hβ a).incl_comm, t4mPair_incl]

/-- The term `L_k (π_a - id) P_k`. -/
def t4m5TermOp (k : Fin (Module.finrank ℝ E)) (a : ℂ) :
    ScOperator (blocks A δ h0 hmono) (blocks A δ h0 hmono) :=
  (t4m5InsOp δ h0 hmono hG k).comp ((Glue249.piOp δ h0 hmono hβ a +
    smulSc (-1) (ScOperator.id (Neck.scPair δ h0 hmono))).comp (t4m5PairOp δ h0 hmono k))

lemma t4m5_sumOp_apply (s : Finset (Fin (Module.finrank ℝ E))) (a : ℂ) (n : ℕ)
    (v : (blocks A δ h0 hmono) n) :
    t4m5SumOp δ h0 hmono hβ hG s a n v = ∑ k ∈ s, saIns A δ h0 hmono (saSig_nonneg hG) n k
      (Glue249.piOp δ h0 hmono hβ a n (t4mPair δ h0 hmono n k v) - t4mPair δ h0 hmono n k v) := by
  change (∑ k ∈ s, _ : _ →L[ℝ] _) v = _
  rw [ContinuousLinearMap.sum_apply]
  rfl

lemma t4m5_termOp_apply (k : Fin (Module.finrank ℝ E)) (a : ℂ) (n : ℕ)
    (v : (blocks A δ h0 hmono) n) :
    t4m5TermOp δ h0 hmono hβ hG k a n v = saIns A δ h0 hmono (saSig_nonneg hG) n k
      (Glue249.piOp δ h0 hmono hβ a n (t4mPair δ h0 hmono n k v) - t4mPair δ h0 hmono n k v) := by
  change saIns A δ h0 hmono (saSig_nonneg hG) n k
    (Glue249.piOp δ h0 hmono hβ a n (t4mPair δ h0 hmono n k v) +
      (-1 : ℝ) • t4mPair δ h0 hmono n k v) = _
  rw [neg_one_smul, ← sub_eq_add_neg]

lemma t4m5_sumOp_insert {s : Finset (Fin (Module.finrank ℝ E))} {k : Fin (Module.finrank ℝ E)}
    (hk : k ∉ s) (a : ℂ) :
    t4m5SumOp δ h0 hmono hβ hG (insert k s) a =
      t4m5TermOp δ h0 hmono hβ hG k a + t4m5SumOp δ h0 hmono hβ hG s a := by
  refine ScOperator.ext_base (ContinuousLinearMap.ext fun v => ?_)
  rw [ScOperator.add_apply, t4m5_sumOp_apply, t4m5_sumOp_apply, t4m5_termOp_apply,
    Finset.sum_insert hk]

lemma t4m5_sumOp_empty (a : ℂ) :
    t4m5SumOp δ h0 hmono hβ hG ∅ a = t4m5SumOp δ h0 hmono hβ hG ∅ 0 :=
  ScOperator.ext_base (ContinuousLinearMap.ext fun v => by
    rw [t4m5_sumOp_apply, t4m5_sumOp_apply, Finset.sum_empty, Finset.sum_empty])

lemma t4mPOp_eq (a : ℂ) :
    t4mPOp δ h0 hmono hβ hG a =
      ScOperator.id (blocks A δ h0 hmono) + t4m5SumOp δ h0 hmono hβ hG Finset.univ a :=
  ScOperator.ext_base (ContinuousLinearMap.ext fun v => by
    rw [ScOperator.add_apply, t4m5_sumOp_apply]
    exact t4mP_apply δ h0 hmono hβ hG a 0 v)

/-- **`π` is in the class `IsScFam n` for every `n`** (`δ₀ > 0`). -/
theorem t4mPOp_isScFam (hδ : 0 < δ 0) (n : ℕ) :
    IsScFam n ℂ (blocks A δ h0 hmono) (blocks A δ h0 hmono) B2 (t4mPOp δ h0 hmono hβ hG) := by
  have hterm : ∀ k, IsScFam n ℂ (blocks A δ h0 hmono) (blocks A δ h0 hmono) B2
      (t4m5TermOp δ h0 hmono hβ hG k) := fun k =>
    ((Glue249.isScFam_piOp δ h0 hmono hβ hδ n).add
      (isScFam_const n B2 (smulSc (-1) (ScOperator.id (Neck.scPair δ h0 hmono))))).sandwich
      (t4m5InsOp δ h0 hmono hG k) (t4m5PairOp δ h0 hmono k)
  have hsum : ∀ s : Finset (Fin (Module.finrank ℝ E)),
      IsScFam n ℂ (blocks A δ h0 hmono) (blocks A δ h0 hmono) B2
        (t4m5SumOp δ h0 hmono hβ hG s) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have e : t4m5SumOp δ h0 hmono hβ hG ∅ = fun _ => t4m5SumOp δ h0 hmono hβ hG ∅ 0 :=
        funext (t4m5_sumOp_empty δ h0 hmono hβ hG)
      rw [e]
      exact isScFam_const n B2 _
    | insert k s hk ih =>
      have e : t4m5SumOp δ h0 hmono hβ hG (insert k s) =
          fun a => t4m5TermOp δ h0 hmono hβ hG k a + t4m5SumOp δ h0 hmono hβ hG s a :=
        funext (t4m5_sumOp_insert δ h0 hmono hβ hG hk)
      rw [e]
      exact (hterm k).add ih
  have e : t4mPOp δ h0 hmono hβ hG =
      fun a => ScOperator.id (blocks A δ h0 hmono) + t4m5SumOp δ h0 hmono hβ hG Finset.univ a :=
    funext (t4mPOp_eq δ h0 hmono hβ hG)
  rw [e]
  exact (isScFam_const n B2 _).add (hsum Finset.univ)

/-- **`(a, v) ↦ π_a v` is sc^n on `B_{1/2} ⊕ blocks` for every `n`** (`δ₀ > 0`). -/
theorem t4mPOp_isSck (hδ : 0 < δ 0) (n : ℕ) :
    IsSck n ((ScBanach.const ℂ).prod (blocks A δ h0 hmono)) (blocks A δ h0 hmono)
      (famDom (blocks A δ h0 hmono) B2) (famMap (t4mPOp δ h0 hmono hβ hG)) :=
  (t4mPOp_isScFam δ h0 hmono hβ hG hδ n).isSck (isOpen_ballπ _)

end Fam

/-! ## Witnesses -/

/-- **All the hypotheses hold together**: an atlas with the standard neck charts, the shifts
`s₀ⱼ = 1` and the gluing charts, a cutoff, a gluing parameter `0 < |a| < a₁`, and the weights
`δ_n = n + 1` (`δ₀ > 0`, strictly increasing). -/
theorem t4m_inv_lvl_witness {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (q : E) :
    ∃ (A : SectionAtlas (E := E) twoSpheres (fun _ => q)) (_ : IsStdNeck A) (_ : ∀ j, A.s0 j = 1)
      (hG : GlueCharts A) (a : ℂ), IsCutoff stdCutoff ∧ a ≠ 0 ∧ ‖a‖ < saA1 hG ∧
        0 < (fun n : ℕ => (n : ℝ) + 1) 0 ∧ StrictMono (fun n : ℕ => (n : ℝ) + 1) := by
  obtain ⟨A, hA, h1, hG, -⟩ := saU_exists_glueAtlas_one (E := E) q
  have hp := saA1_pos hG
  refine ⟨A, hA, h1, hG, ((saA1 hG / 2 : ℝ) : ℂ), isCutoff_stdCutoff, ?_, ?_, by norm_num,
    fun x y h => by simpa using h⟩
  · exact_mod_cast (by linarith : saA1 hG / 2 ≠ 0)
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith

end GWMemoir
