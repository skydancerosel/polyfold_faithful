import GWMemoir.General.SectionClass
import GWMemoir.General.SectionSpaceComplete
import GWMemoir.General.HolAtlasExists
import GWMemoir.GwIsoIsoLoc
import GWMemoir.GwIsoIsoRep

/-!
# The levels of the section space are the classes `(3 + n, δ_n)`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, p. 66: the semi-norms of a
holomorphic atlas define the topology of `H^{3,δ₀}_c(S, u^*TQ)`, whatever the choices.  The first
part of the argument is qualitative: a section has representatives in `H^{3+n,δ_n}`, in a given
atlas, if and only if it is of class `(3 + n, δ_n)` (`SecClass`, which does not refer to an atlas).

* `HolAtlas.IsSeparated`: the coordinate disc of a nodal point contains no other nodal point.  In an
  atlas without this property the neck representatives ask for more regularity at the other nodal
  point.  `HolAtlas.exists_separated`: there are such atlases, as small as one likes.
* `HolAtlas.isRep_toBase_iff`: the relation `IsRep` on level `n`.
* **`HolAtlas.exists_rep_of_secClass`**: a section of class `(3 + n, δ_n)` has representatives of
  level `n`.
* **`HolAtlas.secClass_of_rep`**: a continuous section with representatives of level `n` is of class
  `(3 + n, δ_n)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Module MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {u : X.S → Q}

namespace HolAtlas

variable (A : HolAtlas (E := E) X u)

/-- The coordinate disc of a nodal point contains no other nodal point. -/
def IsSeparated : Prop := ∀ x y : nodalPts X, y.1 ∈ (A.neck x).source → y = x

/-- **There are separated atlases**, with the discs and the necks in given neighbourhoods. -/
theorem exists_separated (hu : Continuous u) (hn : ∀ x y, s(x, y) ∈ X.nodes → u x = u y)
    (W : X.S → Set X.S) (hW : ∀ y, W y ∈ 𝓝 y) :
    ∃ A : HolAtlas (E := E) X u, A.IsSeparated ∧ (∀ x : nodalPts X, A.neckQ x = chartAt E (u x.1) ∧
        (A.neck x).source ⊆ W x.1) ∧
      ∀ i, ∃ y ∉ nodalPts X, A.discQ i = chartAt E (u y) ∧ (A.disc i).source ⊆ W y := by
  have hV : ∀ y, W y ∩ (nodalPts X \ {y})ᶜ ∈ 𝓝 y := fun y =>
    inter_mem (hW y) (((finite_nodalPts X).subset sdiff_subset).isClosed.isOpen_compl.mem_nhds
      fun h => h.2 rfl)
  obtain ⟨A, h1, h2⟩ := exists_subordinate (E := E) hu hn _ hV
  refine ⟨A, fun x y hy => ?_, fun x => ⟨(h1 x).1, (h1 x).2.trans inter_subset_left⟩, fun i => ?_⟩
  · by_contra hne
    exact ((h1 x).2 hy).2 ⟨y.2, fun h => hne (Subtype.ext h)⟩
  · obtain ⟨y, h3, h4, h5⟩ := h2 i
    exact ⟨y, h3, h4, h5.trans inter_subset_left⟩

variable {A} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-! ## 1. The blocks of level `n` -/

/-- The disc block `(i, k)` of an element of level `n`. -/
def discLvl {n : ℕ} (v : (A.blocks δ h0 hmono) n) (i : A.ι) (k : Fin (finrank ℝ E)) :
    H (3 + n) (Neck.δ_nonneg δ h0 hmono n) := v.1 (i, k)

/-- The neck block `(x, k)` of an element of level `n`. -/
def neckLvl {n : ℕ} (v : (A.blocks δ h0 hmono) n) (x : nodalPts X) (k : Fin (finrank ℝ E)) :
    ℝ × H (3 + n) (Neck.δ_nonneg δ h0 hmono n) := v.2 (x, k)

lemma val_discBlock_toBase {n : ℕ} (v : (A.blocks δ h0 hmono) n) (i : A.ι)
    (k : Fin (finrank ℝ E)) :
    H.val (discBlock ((A.blocks δ h0 hmono).toBase n v) i k) = H.val (discLvl v i k) := by
  classical
  have h1 := congrArg (fun w : (A.blocks δ h0 hmono) 0 => w.1 (i, k)) (ScBanach.prod_toBase
    (finPiSc fun _ : A.ι × Fin (finrank ℝ E) => Neck.scCyl δ h0 hmono)
    (finPiSc fun _ : nodalPts X × Fin (finrank ℝ E) => Neck.scCylC δ h0 hmono) n v)
  have h2 := congrFun (finPiScale_toBase (fun _ : A.ι × Fin (finrank ℝ E) =>
    (Neck.scCyl δ h0 hmono).toScScale) n v.1) (i, k)
  exact (congrArg H.val (h1.trans h2)).trans (Neck.val_toBase δ h0 hmono n _)

/-- The neck block of the image on level `0`. -/
lemma neckBlock_toBase {n : ℕ} (v : (A.blocks δ h0 hmono) n) (x : nodalPts X)
    (k : Fin (finrank ℝ E)) : neckBlock ((A.blocks δ h0 hmono).toBase n v) x k =
      ((neckLvl v x k).1, (Neck.scCyl δ h0 hmono).toBase n (neckLvl v x k).2) := by
  classical
  have h1 := congrArg (fun w : (A.blocks δ h0 hmono) 0 => w.2 (x, k)) (ScBanach.prod_toBase
    (finPiSc fun _ : A.ι × Fin (finrank ℝ E) => Neck.scCyl δ h0 hmono)
    (finPiSc fun _ : nodalPts X × Fin (finrank ℝ E) => Neck.scCylC δ h0 hmono) n v)
  have h2 := congrFun (finPiScale_toBase (fun _ : nodalPts X × Fin (finrank ℝ E) =>
    (Neck.scCylC δ h0 hmono).toScScale) n v.2) (x, k)
  refine (h1.trans h2).trans ((ScBanach.prod_toBase (ScBanach.const ℝ) (Neck.scCyl δ h0 hmono) n
    (v.2 (x, k))).trans (Prod.ext ?_ rfl))
  exact ScBanach.const_toBase ℝ n _

lemma neckBlock_toBase_fst {n : ℕ} (v : (A.blocks δ h0 hmono) n) (x : nodalPts X)
    (k : Fin (finrank ℝ E)) :
    (neckBlock ((A.blocks δ h0 hmono).toBase n v) x k).1 = (neckLvl v x k).1 := by
  rw [neckBlock_toBase]

lemma val_neckBlock_toBase {n : ℕ} (v : (A.blocks δ h0 hmono) n) (x : nodalPts X)
    (k : Fin (finrank ℝ E)) :
    H.val (neckBlock ((A.blocks δ h0 hmono).toBase n v) x k).2 = H.val (neckLvl v x k).2 := by
  rw [neckBlock_toBase]
  exact Neck.val_toBase δ h0 hmono n _

/-- The relation `IsRep` read on level `n`. -/
theorem isRep_toBase_iff {n : ℕ} {η : Section E X} {v : (A.blocks δ h0 hmono) n} :
    IsRep η ((A.blocks δ h0 hmono).toBase n v) ↔
      (∀ i k, (H.val (discLvl v i k) : ℝ × ℝ → ℝ) =ᵐ[cyl] A.discRep i k η) ∧
        ∀ x k, (neckLvl v x k).1 = A.neckConst x k η ∧
          (H.val (neckLvl v x k).2 : ℝ × ℝ → ℝ) =ᵐ[cyl] A.neckRep x k η := by
  simp only [IsRep, val_discBlock_toBase, neckBlock_toBase_fst, val_neckBlock_toBase]

/-! ## 2. Representatives of a section of class `(3 + n, δ_n)` -/

section Local

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {f : X.S → F}

/-- The class of `f` read in the strip coordinate of a disc. -/
lemma sobInvAt_discPt {i : A.ι} {p : ℝ × ℝ} (hp : p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 4)
    (hf : SobInvHloc k f (A.discPt i p)) : SobInvAt saGL k (fun q => f (A.discPt i q)) p := by
  have ht := A.mem_disc_target' (i := i) hp
  have h1 := (LocClass.iff_hol (A.disc_hol i) ((A.disc i).map_target ht) f).1 hf
  rw [(A.disc i).right_inv ht] at h1
  exact h1.comp (L₁ := saGL) (ψ := stripDisc) (φ := discStrip) rfl (Eventually.of_forall fun q =>
    ⟨contDiff_stripDisc.contDiffAt, discStrip_stripDisc q,
      (contDiff_discStrip.contDiffAt).differentiableAt (by simp)⟩)

/-- The class of `f` read in the polar coordinates at a nodal point. -/
lemma sobInvAt_neckPt {x : nodalPts X} {p : ℝ × ℝ} (hp : 0 ≤ p.1)
    (hf : SobInvHloc k f (A.neckPt x p)) : SobInvAt saGL k (fun q => f (A.neckPt x q)) p := by
  have h1 := (LocClass.iff_hol (A.neck_hol x) (A.neckPt_mem hp) f).1 hf
  rw [neckPt, (A.neck x).right_inv (A.mem_neck_target hp)] at h1
  exact gwIsoIR_sobInvAt_expPolar h1

end Local

lemma isCompact_discK : IsCompact {p : ℝ × ℝ | p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 8} := by
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_le (by fun_prop) continuous_const) ?_
  refine ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))).isBounded.subset fun p hp => ?_
  simp only [mem_ofPred_eq] at hp
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith [sq_nonneg p.1, sq_nonneg (p.2 - 1 / 2)]

lemma contDiff_discCut : ContDiff ℝ ∞ discCut :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

/-- **The disc representatives of a section of class `H^k_loc` off the nodes** lie in `H^{k,δ}`. -/
theorem exists_disc_rep {k : ℕ} {η : Section E X} (i : A.ι) (l : Fin (finrank ℝ E))
    (h : ∀ y ∈ (A.disc i).source, SobInvHloc k (fun z => rd (A.discQ i) (u z) (η z)) y)
    {d : ℝ} (hd : 0 ≤ d) :
    ∃ v : H k hd, (H.val v : ℝ × ℝ → ℝ) =ᵐ[cyl] A.discRep i l η := by
  refine gwIsoIL_good isCompact_discK (fun p hp => ?_) (fun p hp => ?_) (fun p hp => ?_) hd
  · simp only [mem_ofPred_eq] at hp
    refine ⟨mem_univ _, ?_, ?_⟩ <;> nlinarith [sq_nonneg p.1, sq_nonneg (p.2 - 1 / 2)]
  · rw [discRep_apply, show discCut p = 0 from ?_, zero_mul]
    simp only [mem_ofPred_eq, not_le] at hp
    exact Real.smoothTransition.zero_of_nonpos (by linarith)
  · simp only [mem_ofPred_eq] at hp
    have hp' : p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 4 := by linarith
    have h1 := sobInvAt_discPt hp' (h _ ((A.disc i).map_target (A.mem_disc_target' hp')))
    exact (gwIsoIR_sobInvAt_clm h1 (crdL l)).smul (h := discCut)
      (Eventually.of_forall fun q => contDiff_discCut.contDiffAt)

/-- **The neck representatives of a section of class `(k, δ)`** lie in `H^{k,δ}`. -/
theorem exists_neck_rep {k : ℕ} {d : ℝ} {η : Section E X} (hA : A.IsSeparated) (x : nodalPts X)
    (l : Fin (finrank ℝ E))
    (h : ∀ y ∈ (A.neck x).source, PtClass k d (fun z => rd (A.neckQ x) (u z) (η z)) y)
    (hd : 0 ≤ d) : ∃ v : H k hd, (H.val v : ℝ × ℝ → ℝ) =ᵐ[cyl] A.neckRep x l η := by
  set f : X.S → E := fun z => rd (A.neckQ x) (u z) (η z)
  set R := A.neckRep x l η
  -- the class at every point
  have hR : ∀ p, SobInvAt saGL k R p := by
    intro p
    by_cases hp : 0 ≤ p.1
    · have hy : A.neckPt x p ∉ nodalPts X := fun hy =>
        A.neckPt_ne (x := x) hp (congrArg Subtype.val (hA x ⟨_, hy⟩ (A.neckPt_mem hp)))
      have h1 := sobInvAt_neckPt hp ((h _ (A.neckPt_mem hp)).off hy)
      have h2 := (gwIsoIR_sobInvAt_clm h1 (crdL l)).add
        (sobInvAt_const saGL (-A.neckConst x l η) p)
      refine (h2.smul (h := fun q : ℝ × ℝ => Real.smoothTransition q.1)
        (Eventually.of_forall fun q => (Real.smoothTransition.contDiff.comp
          contDiff_fst).contDiffAt)).congr (Eventually.of_forall fun q => ?_)
      simp only [R, neckRep_apply, Pi.add_apply, crdL_apply, smul_eq_mul, sub_eq_add_neg]
      rfl
    · push Not at hp
      refine (sobInvAt_const saGL (0 : ℝ) p).congr ?_
      filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds hp)] with q hq
      have hq' : q.1 < 0 := hq
      simp only [R, neckRep_apply]
      rw [Real.smoothTransition.zero_of_nonpos hq'.le, zero_mul]
  have hRp : ∀ s t (n : ℤ), R (s, t + n) = R (s, t) := fun s t n => by
    have h1 : Function.Periodic (fun t => R (s, t)) 1 := fun t => neckRep_add_one x l η s t
    have := h1.int_mul n t
    simpa only [mul_one] using this
  -- the end
  obtain ⟨s₀, -, -, h3⟩ := (h _ (A.neck_mem x)).node_read x.2 (A.neck_hol x) (A.neck_mem x)
    (A.neck_zero x)
  set S := max s₀ 1
  obtain ⟨hd', b, hb⟩ := h3 S (le_max_left _ _) (crdL l)
  have hS : 1 ≤ S := le_max_right _ _
  have hcut : ContDiff ℝ ∞ fun q : ℝ × ℝ => 1 - Real.smoothTransition (q.1 - S) :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_fst.sub contDiff_const))
  have hF0 : ∀ q : ℝ × ℝ, q.1 ∉ Icc 0 (S + 1) →
      (1 - Real.smoothTransition (q.1 - S)) • R q = 0 := fun q hq => by
    by_cases hq0 : q.1 ≤ 0
    · simp only [R, neckRep_apply]
      rw [Real.smoothTransition.zero_of_nonpos hq0, zero_mul, smul_zero]
    · have : S + 1 < q.1 := by
        by_contra hc
        exact hq ⟨(not_le.1 hq0).le, not_lt.1 hc⟩
      rw [Real.smoothTransition.one_of_one_le (by linarith), sub_self, zero_smul]
  obtain ⟨a, ha⟩ := gwIsoIL_good_per (k := k) (a := 0) (b := S + 1)
    (F := fun q => (1 - Real.smoothTransition (q.1 - S)) • R q)
    (fun s t n => by simp only [hRp]) hF0
    (fun z => (hR z).smul (h := fun q : ℝ × ℝ => 1 - Real.smoothTransition (q.1 - S))
      (Eventually.of_forall fun q => hcut.contDiffAt)) hd
  refine ⟨a + b, ?_⟩
  filter_upwards [val_add_ae a b, ha, hb] with q h1 h2 h4
  rw [h1, h2]
  refine (congrArg (_ + ·) h4).trans ?_
  simp only [smul_eq_mul, R, neckRep_apply, neckConst_eq, crdL_apply, map_sub]
  change (1 - Real.smoothTransition (q.1 - S)) * (Real.smoothTransition q.1 *
    (crd l (f (A.neckPt x q)) - crd l (f x.1))) + Real.smoothTransition (q.1 - S) *
    (crd l (f (A.neckPt x q)) - crd l (f x.1)) = Real.smoothTransition q.1 *
    (crd l (f (A.neckPt x q)) - crd l (f x.1))
  by_cases hq : q.1 ≤ S
  · rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 hq)]; ring
  · push Not at hq
    rw [Real.smoothTransition.one_of_one_le (hS.trans hq.le)]; ring

/-- **A section of class `(3 + n, δ_n)` has representatives of level `n`.** -/
theorem exists_rep_of_secClass (hA : A.IsSeparated) {n : ℕ}
    (hu : MapClass (E := E) (3 + n) (δ n) u) {η : Section E X} (h : SecClass (3 + n) (δ n) u η) :
    ∃ v : (A.blocks δ h0 hmono) n, IsRep η ((A.blocks δ h0 hmono).toBase n v) := by
  have hk : 3 ≤ 3 + n := Nat.le_add_right 3 n
  choose a ha using fun (q : A.ι × Fin (finrank ℝ E)) => exists_disc_rep (A := A) (η := η) q.1 q.2
    (fun y hy => (h.read hk hu (A.discQ_mem q.1) (A.disc_image q.1 y hy)).off
      fun hyn => Set.disjoint_left.1 (A.disc_avoid q.1) hy hyn) (Neck.δ_nonneg δ h0 hmono n)
  choose b hb using fun (q : nodalPts X × Fin (finrank ℝ E)) => exists_neck_rep (η := η) hA q.1 q.2
    (fun y hy => h.read hk hu (A.neckQ_mem q.1) (A.neck_image q.1 y hy))
    (Neck.δ_nonneg δ h0 hmono n)
  exact ⟨((fun q => a q), fun q => (A.neckConst q.1 q.2 η, b q)),
    isRep_toBase_iff.2 ⟨fun i k => ha (i, k), fun x k => ⟨rfl, hb (x, k)⟩⟩⟩

/-! ## 3. The class of a section with representatives of level `n` -/

/-- **Local class from a disc representative**, at the points of the core of the disc. -/
theorem hloc_of_disc_rep {k : ℕ} {d : ℝ} {hd : 0 ≤ d} (hu : Continuous u) {η : Section E X}
    (hc : IsContSection u η) (i : A.ι) (v : Fin (finrank ℝ E) → H k hd)
    (hv : ∀ l, (H.val (v l) : ℝ × ℝ → ℝ) =ᵐ[cyl] A.discRep i l η) {y : X.S}
    (hy : y ∈ (A.disc i).source) (hy' : (discStrip (A.disc i y)).1 ^ 2 +
      ((discStrip (A.disc i y)).2 - 1 / 2) ^ 2 ≤ 1 / 16) :
    SobInvHloc k (fun z => rd (A.discQ i) (u z) (η z)) y := by
  set f : X.S → E := fun z => rd (A.discQ i) (u z) (η z)
  set g : ℂ → E := f ∘ (A.disc i).symm
  set p₁ := discStrip (A.disc i y)
  have hpl : ∀ p, sobInv_pl sobInv_Lℂ 0 4 p = stripDisc p := fun p => by
    simp only [sobInv_pl, sobInv_Lℂ, stripDisc, Complex.equivRealProdCLM_symm_apply, zero_add]
    rw [Complex.real_smul]; push_cast; ring
  have hk : ∀ l, (H.val (v l) : ℝ × ℝ → ℝ) =ᵐ[cyl] sobInv_cut sobInv_Lℂ g (crdL l) 0 4 :=
    fun l => (hv l).trans (Eventually.of_forall fun p => by
      simp only [sobInv_cut, hpl]; rfl)
  have hℓ : ∀ ℓ : E →L[ℝ] ℝ, SobInvGood k (sobInv_cut sobInv_Lℂ g ℓ 0 4) := fun ℓ =>
    saG_good_of_ae hd _ ((saG_val_sum hd Finset.univ (fun l => ℓ (Module.finBasis ℝ E l))
      (fun l => v l) hk).trans (Eventually.of_forall fun p => by
        simp only [sobInv_cut, crdL_apply]
        rw [saG_clm_expand ℓ, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring))
  have hre : ∀ ℓ : E →L[ℝ] ℝ, SobInvGood k (sobInv_cut sobInv_Lℂ g ℓ (A.disc i y) (4 * (1 / 16))) :=
    fun ℓ => by
      have := saG_recentre (hℓ ℓ) hy'
      rwa [hpl, stripDisc_discStrip] at this
  have hgc : ContinuousAt g (A.disc i y) :=
    ContinuousAt.comp_of_eq (hc.continuousAt_rd hu (A.discQ_mem i) (A.disc_image i y hy))
      ((A.disc i).continuousAt_symm ((A.disc i).map_source hy)) ((A.disc i).left_inv hy)
  exact (LocClass.iff_hol (A.disc_hol i) hy f).2 (saG_sobInvAt_of_cut hgc (by norm_num) hre)

/-- **Local class from the neck representatives**, at the points with `s ≥ 1`. -/
theorem hloc_of_neck_rep {k : ℕ} {d : ℝ} {hd : 0 ≤ d} (hu : Continuous u) {η : Section E X}
    (hc : IsContSection u η) (x : nodalPts X) (v : Fin (finrank ℝ E) → H k hd)
    (hv : ∀ l, (H.val (v l) : ℝ × ℝ → ℝ) =ᵐ[cyl] A.neckRep x l η) {p : ℝ × ℝ} (hp : 1 ≤ p.1) :
    SobInvHloc k (fun z => rd (A.neckQ x) (u z) (η z)) (A.neckPt x p) := by
  set f : X.S → E := fun z => rd (A.neckQ x) (u z) (η z)
  have hp0 : 0 ≤ p.1 := by linarith
  have hfc : ContinuousAt f (A.neckPt x p) :=
    hc.continuousAt_rd hu (A.neckQ_mem x) (A.neck_image x _ (A.neckPt_mem hp0))
  have h1 : SobInvAt saGL k (fun q => f (A.neckPt x q)) p := by
    refine saG_neck_sobInvAt (s₀ := 0) (c := f x.1) (by linarith) (fun s t n => ?_)
      (ContinuousAt.comp (g := f) hfc (A.continuousAt_neckPt hp0)) hd v fun l => ?_
    · have h2 : Function.Periodic (fun t => f (A.neckPt x (s, t))) 1 := fun t => by
        simp only [neckPt_add_one]
      have := h2.int_mul n t
      simpa only [mul_one] using this
    · refine (hv l).trans (Eventually.of_forall fun q => ?_)
      simp only [neckRep_apply, neckConst_eq, add_zero, Prod.mk.eta]
      rfl
  exact p1kt_hloc_of_polar (A.neck_hol x) (A.mem_neck_target hp0) h1

/-- **The class at a nodal point from the neck representatives.** -/
theorem node_of_neck_rep {k : ℕ} {d : ℝ} {hd : 0 ≤ d} (hu : Continuous u) {η : Section E X}
    (hc : IsContSection u η) (x : nodalPts X) (v : Fin (finrank ℝ E) → H k hd)
    (hv : ∀ l, (H.val (v l) : ℝ × ℝ → ℝ) =ᵐ[cyl] A.neckRep x l η) :
    NodeClass k d (fun z => rd (A.neckQ x) (u z) (η z)) x.1 := by
  set f : X.S → E := fun z => rd (A.neckQ x) (u z) (η z)
  refine ⟨A.neck x, A.neck_hol x, A.neck_mem x, A.neck_zero x, ?_⟩
  refine EndClass.of_rep hd (s₀ := 0) (fun p hp => ?_) (fun s t _ => ?_) fun l => ⟨hd, v l, ?_⟩
  · have hfc : ContinuousAt f (A.neckPt x p) :=
      hc.continuousAt_rd hu (A.neckQ_mem x) (A.neck_image x _ (A.neckPt_mem hp))
    exact ContinuousAt.comp (g := f) hfc (A.continuousAt_neckPt hp)
  · simp only [expPolar_add_one]
  · refine (hv l).trans (Eventually.of_forall fun q => ?_)
    simp only [neckRep_apply, neckConst_eq, sub_zero, map_sub]
    rfl

/-- **A continuous section with representatives of level `n` is of class `(3 + n, δ_n)`.** -/
theorem secClass_of_rep (hu : Continuous u) {n : ℕ} {η : Section E X} (hc : IsContSection u η)
    {v : (A.blocks δ h0 hmono) n} (hv : IsRep η ((A.blocks δ h0 hmono).toBase n v)) :
    SecClass (3 + n) (δ n) u η := by
  obtain ⟨hv1, hv2⟩ := isRep_toBase_iff.1 hv
  intro y
  by_cases hyn : y ∈ nodalPts X
  · refine ⟨A.neckQ ⟨y, hyn⟩, A.neckQ_mem _, A.neck_image _ y (A.neck_mem ⟨y, hyn⟩),
      fun h => absurd hyn h, fun _ => ?_⟩
    exact node_of_neck_rep hu hc ⟨y, hyn⟩ (fun l => (neckLvl v ⟨y, hyn⟩ l).2) fun l =>
      (hv2 ⟨y, hyn⟩ l).2
  rcases A.cover_cases y with ⟨i, hy, hp⟩ | ⟨x, rfl⟩ | ⟨x, p, hp, rfl⟩
  · exact ⟨A.discQ i, A.discQ_mem i, A.disc_image i y hy,
      fun _ => hloc_of_disc_rep hu hc i (fun l => discLvl v i l) (hv1 i) hy hp,
      fun h => absurd h hyn⟩
  · exact absurd x.2 hyn
  · exact ⟨A.neckQ x, A.neckQ_mem x, A.neck_image x _ (A.neckPt_mem (by linarith)),
      fun _ => hloc_of_neck_rep hu hc x (fun l => (neckLvl v x l).2) (fun l => (hv2 x l).2) hp,
      fun h => absurd h hyn⟩

/-- **Level `n` of the space of the sections**: the sections of class `(3 + n, δ_n)` with equal
values at the two points of each nodal pair. -/
theorem exists_level_iff (hA : A.IsSeparated) {n : ℕ} (hu : MapClass (E := E) (3 + n) (δ n) u)
    (η : Section E X) : (∃ v : (A.blocks δ h0 hmono) n, IsContSection u η ∧
      IsRep η ((A.blocks δ h0 hmono).toBase n v)) ↔ SecClass (3 + n) (δ n) u η :=
  ⟨fun ⟨_, hc, hv⟩ => secClass_of_rep hu.continuous hc hv, fun h =>
    let ⟨v, hv⟩ := exists_rep_of_secClass (h0 := h0) (hmono := hmono) hA hu h
    ⟨v, h.isContSection (Nat.le_add_right 3 n) hu.continuous, hv⟩⟩

end HolAtlas

end GWMemoir.General
