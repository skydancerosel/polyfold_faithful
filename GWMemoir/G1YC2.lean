import GWMemoir.G1YC1

/-!
# Families of uniformizers with finite groups: Theorem 3.22 from shapes, second countability

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 3.10,
Theorem 3.22, Theorem 1.6, read against the 2021 book, Definition 19.4.1 (v1) and Theorem 19.2.2.

`Φ_i`, `i ∈ κ`, is a family of uniformizers with finite groups on a groupoidal category `C`.

* `G1ycCov Φ`: every object is isomorphic to an object of some chart; `g1ycHB`: Proposition 3.10.
* **`G1ycClosed Φ`**: every `o ∈ O_i` has an open neighbourhood `U` such that for all `j`: if
  `x_k ∈ U`, `Φ_i(x_k) ≅ Φ_j(p_k)` and `p_k → p` in `O_j`, then `Φ_j(p)` is isomorphic to an object
  of the chart `i`.  No convergence of `x_k` is asked for.
* **`g1yc_theorem_3_22_iff`**: for every transition data, Theorem 3.22 is `G1ycClosed Φ`.
* **`G1ycShape Φ`**: spaces of shapes `B_i`, continuous maps `sh_i : O_i → B_i` and relations
  `R_ij` ("the shapes are isomorphic") such that isomorphic objects have isomorphic shapes, and
  the chart `i` contains all objects over its shapes: if `R_ij(b, sh_j(p))`, then
  `Φ_j(p) ≅ Φ_i(q)` for some `q` over `b`.
* **`G1ycShape.closed`**: if the `B_i` are locally compact and the `R_ij` are closed, then
  `G1ycClosed Φ`.  For tori the shapes are the parameters `τ` and `a`, and `R` is closed because
  `SL₂(ℤ)` acts properly.
* `g1ycClosed_of_coarse`: the same for one invariant with values in a regular space.
* **`g1yc_subseq`**, **`G1ycShape.subseq`**: if `q_k → q` in `O_i`, `Φ_i(q_k) ≅ Φ_j(q'_k)` and
  the shapes of `q'_k` converge in `B_j`, then a subsequence of `q'_k` converges in `O_j`.
* **`g1yc_theorem_1_6_sc`**: second countability for countably many second countable charts.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

universe u

open GroupoidStr (TransitionSet)

section Fam

variable {C : GroupoidalCategory.{u}} {κ : Type*} (Φ : κ → C.Uniformizer)

/-! ## 1. The covering and closure conditions -/

/-- **Every object is isomorphic to an object of some chart** (memoir Proposition 3.10). -/
def G1ycCov : Prop := ∀ α : C.Obj, ∃ i q, C.toGroupoidStr.Isomorphic α ((Φ i).obj q)

/-- **The closure condition**, with one neighbourhood for all targets. -/
def G1ycClosed : Prop :=
  ∀ i (o : (Φ i).O), ∃ U : Set (Φ i).O, IsOpen U ∧ o ∈ U ∧
    ∀ j (x : ℕ → (Φ i).O) (p : ℕ → (Φ j).O) (p₀ : (Φ j).O), (∀ k, x k ∈ U) →
      (∀ k, C.toGroupoidStr.Isomorphic ((Φ i).obj (x k)) ((Φ j).obj (p k))) →
      Tendsto p atTop (𝓝 p₀) → ∃ x₀, C.toGroupoidStr.Isomorphic ((Φ i).obj x₀) ((Φ j).obj p₀)

variable {Φ}

/-- For a finite family the closure condition may be asked for pair by pair. -/
theorem g1ycClosed_of_finite [Finite κ] (h : ∀ i j (o : (Φ i).O), ∃ U : Set (Φ i).O,
    IsOpen U ∧ o ∈ U ∧ ∀ (x : ℕ → (Φ i).O) (p : ℕ → (Φ j).O) (p₀ : (Φ j).O), (∀ k, x k ∈ U) →
      (∀ k, C.toGroupoidStr.Isomorphic ((Φ i).obj (x k)) ((Φ j).obj (p k))) →
      Tendsto p atTop (𝓝 p₀) → ∃ x₀, C.toGroupoidStr.Isomorphic ((Φ i).obj x₀) ((Φ j).obj p₀)) :
    G1ycClosed Φ := fun i o => by
  choose U hU hoU hc using fun j => h i j o
  exact ⟨⋂ j, U j, isOpen_iInter_of_finite hU, mem_iInter.2 hoU, fun j x p p₀ hx =>
    hc j x p p₀ fun k => mem_iInter.1 (hx k) j⟩

/-- **Memoir Proposition 3.10**, on isomorphism classes. -/
theorem g1ycHB (hcov : G1ycCov Φ) : (g1ycUC Φ).HasClassUniformizers := fun z => by
  obtain ⟨α, rfl⟩ := C.toGroupoidStr.surjective_π z
  obtain ⟨i, q, h⟩ := hcov α
  exact ⟨(Φ i).obj q, (C.π_eq_π_iff.2 h).symm, Φ i, i, rfl, q, rfl⟩

/-! ## 2. The sequence lemma -/

/-- **Partners converge along a subsequence**: if `q_k → q₀`, `Φ_i(q_k) ≅ Φ_j(q'_k)`, and
`Φ_i(q₀)` is isomorphic to an object of the chart `j`, then a subsequence of `q'_k` converges to
such a point.  The limit is found by the continuity of the local transitions. -/
theorem g1yc_subseq {Λ : Type*} [Group Λ] [TopologicalSpace Λ] [IsTopologicalGroup Λ]
    {I : G1ycInv Φ Λ} {i j : κ} (hL : G1ycLoc I i j) {q : ℕ → (Φ i).O} {q₀ : (Φ i).O}
    (hq : Tendsto q atTop (𝓝 q₀)) {q' : ℕ → (Φ j).O}
    (hiso : ∀ k, C.toGroupoidStr.Isomorphic ((Φ i).obj (q k)) ((Φ j).obj (q' k)))
    (hq₀ : ∃ y, C.toGroupoidStr.Isomorphic ((Φ i).obj q₀) ((Φ j).obj y)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ y, Tendsto (q' ∘ φ) atTop (𝓝 y) ∧
      C.toGroupoidStr.Isomorphic ((Φ i).obj q₀) ((Φ j).obj y) := by
  have := (Φ j).continuousConstSMul
  obtain ⟨y₀, hy₀⟩ := hq₀
  obtain ⟨h, rfl, -⟩ := g1yc_trans_exists_iff.2 hy₀
  obtain ⟨V, F, hV, hsV, -, hsrc, ⟨g, hd⟩, -⟩ := hL.exists_germ h
  have hev : ∀ᶠ k in atTop, ∃ γ : (Φ j).G, q k ∈ V ∧ γ • (F (q k)).tgt = q' k := by
    filter_upwards [hq.eventually (hV.mem_nhds hsV)] with k hk
    obtain ⟨a, ha, ha'⟩ := g1yc_trans_exists_iff.2 (hiso k)
    obtain ⟨γ, hγ⟩ := exists_transl (a := F (q k)) (b := a) (ha.trans (hsrc _ hk).symm)
    exact ⟨γ, hk, by rw [← ha', ← hγ]; rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : (Φ j).G, ∃ᶠ k in atTop, q k ∈ V ∧ γ • (F (q k)).tgt = q' k := by
    by_contra hno
    push Not at hno
    obtain ⟨k, ⟨γ, h1, h2⟩, h3⟩ := (hev.and (eventually_all.2 hno)).exists
    exact h3 γ h1 h2
  obtain ⟨φ, hφ, hP⟩ := extraction_of_frequently_atTop hγ
  have hc : ContinuousAt (fun q => (F q).tgt) h.src :=
    hd.isScSmoothOn.continuousOn.continuousAt (hV.mem_nhds hsV)
  refine ⟨φ, hφ, γ • (F h.src).tgt, ?_, ?_⟩
  · exact ((hc.tendsto.comp (hq.comp hφ.tendsto_atTop)).const_smul γ).congr fun k => (hP k).2
  · have e := g1yc_iso_of_trans (transl γ (F h.src))
    rwa [transl_src, transl_tgt, hsrc _ hsV] at e

/-! ## 3. Shapes -/

variable (Φ) in
/-- **Shapes for a family of charts**: the chart `i` maps to a space of shapes `B_i` and contains
all objects over its shapes. -/
structure G1ycShape where
  /-- The space of shapes of the chart `i`. -/
  B : κ → Type*
  [top : ∀ i, TopologicalSpace (B i)]
  /-- The shape. -/
  sh : ∀ i, (Φ i).O → B i
  sh_cont : ∀ i, Continuous (sh i)
  /-- The relation "the shapes are isomorphic". -/
  R : ∀ i j, B i → B j → Prop
  R_of_iso : ∀ i j q q', C.toGroupoidStr.Isomorphic ((Φ i).obj q) ((Φ j).obj q') →
    R i j (sh i q) (sh j q')
  /-- Every object of the chart `j` over a shape isomorphic to `b ∈ B_i` is in the chart `i`. -/
  exists_over : ∀ i j b q', R i j b (sh j q') →
    ∃ q, sh i q = b ∧ C.toGroupoidStr.Isomorphic ((Φ i).obj q) ((Φ j).obj q')

attribute [instance] G1ycShape.top

namespace G1ycShape

variable (S : G1ycShape Φ)

/-- **Properness of the shapes**: every `b ∈ B_i` has a neighbourhood `N` such that, for all `j`,
the shapes in `B_j` which are isomorphic to an element of `N` have limits only among those
isomorphic to an element of `B_i`. -/
def Proper : Prop :=
  ∀ i (b : S.B i), ∃ N ∈ 𝓝 b, ∀ j (x : ℕ → S.B i) (c : ℕ → S.B j) (c₀ : S.B j),
    (∀ k, x k ∈ N) → (∀ k, S.R i j (x k) (c k)) → Tendsto c atTop (𝓝 c₀) → ∃ b₀, S.R i j b₀ c₀

/-- **Locally compact spaces of shapes with closed relations are proper.** -/
theorem proper_of_isClosed [∀ i, WeaklyLocallyCompactSpace (S.B i)]
    (hR : ∀ i j, IsClosed {p : S.B i × S.B j | S.R i j p.1 p.2}) : S.Proper := by
  intro i b
  obtain ⟨K, hK, hbK⟩ := exists_compact_mem_nhds b
  refine ⟨K, hbK, fun j x c c₀ hx hxc hc => ?_⟩
  let l : Ultrafilter ℕ := Ultrafilter.of atTop
  have hl : (l : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨b₀, -, hb₀⟩ := hK.ultrafilter_le_nhds (l.map x)
    (le_principal_iff.2 (Ultrafilter.mem_map.2 (univ_mem' hx)))
  have hb₀' : Tendsto x l (𝓝 b₀) := hb₀
  exact ⟨b₀, (hR i j).mem_of_tendsto (hb₀'.prodMk_nhds (hc.mono_left hl))
    (Eventually.of_forall hxc)⟩

/-- **The closure condition from properness of the shapes.** -/
theorem closed_of_proper (hP : S.Proper) : G1ycClosed Φ := by
  intro i o
  obtain ⟨N, hN, h⟩ := hP i (S.sh i o)
  obtain ⟨N', hN', hNo, hoN⟩ := mem_nhds_iff.1 hN
  refine ⟨S.sh i ⁻¹' N', hNo.preimage (S.sh_cont i), hoN, fun j x p p₀ hx hiso hp => ?_⟩
  obtain ⟨b₀, hb₀⟩ := h j (fun k => S.sh i (x k)) (fun k => S.sh j (p k)) (S.sh j p₀)
    (fun k => hN' (hx k)) (fun k => S.R_of_iso i j _ _ (hiso k))
    (((S.sh_cont j).tendsto p₀).comp hp)
  obtain ⟨q, -, hq⟩ := S.exists_over i j b₀ p₀ hb₀
  exact ⟨q, hq⟩

/-- **The closure condition from closed relations on locally compact spaces of shapes.** -/
theorem closed [∀ i, WeaklyLocallyCompactSpace (S.B i)]
    (hR : ∀ i j, IsClosed {p : S.B i × S.B j | S.R i j p.1 p.2}) : G1ycClosed Φ :=
  S.closed_of_proper (S.proper_of_isClosed hR)

/-- **Convergence of the shapes gives convergence of the objects**: if `q_k → q₀` in `O_i`,
`Φ_i(q_k) ≅ Φ_j(q'_k)`, the shapes `sh_j(q'_k)` converge to `c₀ ∈ B_j` and `R_ij` is closed, then a
subsequence of `q'_k` converges in `O_j`, to a point `y` with `Φ_i(q₀) ≅ Φ_j(y)`. -/
theorem subseq {Λ : Type*} [Group Λ] [TopologicalSpace Λ] [IsTopologicalGroup Λ]
    {I : G1ycInv Φ Λ} {i j : κ} (hL : G1ycLoc I i j)
    (hR : IsClosed {p : S.B i × S.B j | S.R i j p.1 p.2})
    (hs : ∀ b c, S.R i j b c → S.R j i c b) {q : ℕ → (Φ i).O} {q₀ : (Φ i).O}
    (hq : Tendsto q atTop (𝓝 q₀)) {q' : ℕ → (Φ j).O}
    (hiso : ∀ k, C.toGroupoidStr.Isomorphic ((Φ i).obj (q k)) ((Φ j).obj (q' k))) {c₀ : S.B j}
    (hc : Tendsto (fun k => S.sh j (q' k)) atTop (𝓝 c₀)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ y, Tendsto (q' ∘ φ) atTop (𝓝 y) ∧
      C.toGroupoidStr.Isomorphic ((Φ i).obj q₀) ((Φ j).obj y) := by
  have h : S.R i j (S.sh i q₀) c₀ :=
    hR.mem_of_tendsto ((((S.sh_cont i).tendsto q₀).comp hq).prodMk_nhds hc)
      (Eventually.of_forall fun k => S.R_of_iso i j _ _ (hiso k))
  obtain ⟨y, -, hy⟩ := S.exists_over j i c₀ q₀ (hs _ _ h)
  exact g1yc_subseq hL hq hiso ⟨y, g1yc_iso_symm hy⟩

end G1ycShape

/-- **The closure condition from one invariant** `m` of isomorphism classes with values in a
regular space, if the chart `i` consists of all objects with `m ∈ D_i`, `D_i` open. -/
theorem g1ycClosed_of_coarse {M : Type*} [TopologicalSpace M] [RegularSpace M] (m : C.Obj → M)
    (hm : ∀ α β, C.toGroupoidStr.Isomorphic α β → m α = m β)
    (hc : ∀ i, Continuous fun q => m ((Φ i).obj q)) (D : κ → Set M) (hD : ∀ i, IsOpen (D i))
    (hDi : ∀ i q, m ((Φ i).obj q) ∈ D i)
    (hex : ∀ i j q', m ((Φ j).obj q') ∈ D i →
      ∃ q, C.toGroupoidStr.Isomorphic ((Φ i).obj q) ((Φ j).obj q')) : G1ycClosed Φ := by
  intro i o
  obtain ⟨N, hN, hNc, hND⟩ := exists_mem_nhds_isClosed_subset ((hD i).mem_nhds (hDi i o))
  obtain ⟨N', hN', hNo, hoN⟩ := mem_nhds_iff.1 hN
  refine ⟨(fun q => m ((Φ i).obj q)) ⁻¹' N', hNo.preimage (hc i), hoN,
    fun j x p p₀ hx hiso hp => hex i j p₀ (hND ?_)⟩
  refine hNc.mem_of_tendsto (((hc j).tendsto p₀).comp hp) (Eventually.of_forall fun k => ?_)
  change m ((Φ j).obj (p k)) ∈ N
  rw [← hm _ _ (hiso k)]
  exact hN' (hx k)

end Fam

/-! ## 4. Theorem 3.22 and second countability -/

section Top

variable {C : GroupoidalCategory.{1}} {κ : Type*} {Φ : κ → C.Uniformizer}

/-- The closure condition for the members of the construction. -/
theorem G1ycClosed.unif (h : G1ycClosed Φ) (Ψ : (g1ycUC Φ).Unif) (o : Ψ.1.O) :
    ∃ U : Set Ψ.1.O, IsOpen U ∧ o ∈ U ∧ ∀ (Ψ' : (g1ycUC Φ).Unif) (x : ℕ → Ψ.1.O)
      (p : ℕ → Ψ'.1.O) (p₀ : Ψ'.1.O), (∀ k, x k ∈ U) →
      (∀ k, C.toGroupoidStr.Isomorphic (Ψ.1.obj (x k)) (Ψ'.1.obj (p k))) →
      Tendsto p atTop (𝓝 p₀) → ∃ x₀, C.toGroupoidStr.Isomorphic (Ψ.1.obj x₀) (Ψ'.1.obj p₀) := by
  obtain ⟨i, hi⟩ := g1ycUC_unif Ψ
  obtain ⟨Ψ, hm⟩ := Ψ
  change Ψ = Φ i at hi
  subst hi
  obtain ⟨U, hU, hoU, hc⟩ := h i o
  refine ⟨U, hU, hoU, fun Ψ' => ?_⟩
  obtain ⟨j, hj⟩ := g1ycUC_unif Ψ'
  obtain ⟨Ψ', hm'⟩ := Ψ'
  change Ψ' = Φ j at hj
  subst hj
  exact hc j

/-- **Memoir Theorem 3.22** (properness (v1) of 2021 Definition 19.4.1) for every transition data,
from the closure condition. -/
theorem g1yc_theorem_3_22 (h : G1ycClosed Φ) (T : (g1ycUC Φ).TransitionData) :
    Theorem_3_22 (g1ycUC Φ) T := by
  intro (Ψ : (g1ycUC Φ).Unif) o
  obtain ⟨U, hU, hoU, hc⟩ := h.unif Ψ o
  refine ⟨U, hU, hoU, fun (Ψ' : (g1ycUC Φ).Unif) e hs p hp => ?_⟩
  let F : (g1ycUC Φ).TransitionData := (basicOf (g1ycUC Φ) T).rep
  obtain ⟨x₀, hx₀⟩ := hc Ψ' (fun k => (e k : Ψ.1.Trans Ψ'.1).src)
    (fun k => (e k : Ψ.1.Trans Ψ'.1).tgt) p hs
    (fun k => g1yc_iso_of_trans (e k : Ψ.1.Trans Ψ'.1)) hp
  obtain ⟨a, ha, -⟩ := g1yc_trans_exists_iff.2 (g1yc_iso_symm hx₀)
  obtain ⟨φ, hφ, m, -, hm⟩ := F.exists_tendsto_subseq_of_tendsto_src (Ψ := Ψ') (Ψ' := Ψ)
    (fun k => F.toTr (e k : Ψ.1.Trans Ψ'.1).inv) a (by rw [ha]; exact hp)
  refine ⟨φ, hφ, F.toTr (m : Ψ'.1.Trans Ψ.1).inv, ?_⟩
  exact (((F.continuous_inv Ψ' Ψ).tendsto m).comp hm).congr fun k =>
    TransitionSet.inv_inv (e (φ k) : Ψ.1.Trans Ψ'.1)

/-- **Theorem 3.22 is the closure condition**, for every transition data. -/
theorem g1yc_theorem_3_22_iff (T : (g1ycUC Φ).TransitionData) :
    Theorem_3_22 (g1ycUC Φ) T ↔ G1ycClosed Φ := by
  refine ⟨fun h i o => ?_, fun h => g1yc_theorem_3_22 h T⟩
  let Ψ : (g1ycUC Φ).Unif := ⟨Φ i, (Φ i).obj o, i, rfl, o, rfl⟩
  obtain ⟨U, hU, hoU, hc⟩ := h Ψ o
  refine ⟨U, hU, hoU, fun j x p p₀ hx hiso hp => ?_⟩
  let Ψ' : (g1ycUC Φ).Unif := ⟨Φ j, (Φ j).obj p₀, j, rfl, p₀, rfl⟩
  let F : (g1ycUC Φ).TransitionData := (basicOf (g1ycUC Φ) T).rep
  choose e hes het using fun k => g1yc_trans_exists_iff.2 (hiso k)
  obtain ⟨φ, hφ, m, hm⟩ := hc Ψ' (fun k => F.toTr (Ψ := Ψ) (Ψ' := Ψ') (e k))
    (fun k => (hes k).symm ▸ hx k) p₀ (hp.congr fun k => (het k).symm)
  have h1 : Tendsto (fun k => p (φ k)) atTop (𝓝 (m : Ψ.1.Trans Ψ'.1).tgt) :=
    (((F.isLocalHomeomorph_tgt Ψ Ψ').continuous.tendsto m).comp hm).congr fun k => het (φ k)
  have h2 : (m : Ψ.1.Trans Ψ'.1).tgt = p₀ :=
    tendsto_nhds_unique h1 (hp.comp hφ.tendsto_atTop)
  have h3 := g1yc_iso_of_trans (m : Ψ.1.Trans Ψ'.1)
  rw [h2] at h3
  exact ⟨_, h3⟩

/-- **A space covered by the images of countably many second countable spaces under continuous
open maps is second countable.** -/
theorem g1yc_secondCountable_of_countable {ι Z : Type*} [Countable ι] [TopologicalSpace Z]
    {X : ι → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, SecondCountableTopology (X i)]
    {f : ∀ i, X i → Z} (hc : ∀ i, Continuous (f i)) (ho : ∀ i, IsOpenMap (f i))
    (hs : ∀ z, ∃ i x, f i x = z) : SecondCountableTopology Z := by
  have hf : IsOpenQuotientMap fun p : Σ i, X i => f p.1 p.2 :=
    ⟨fun z => let ⟨i, x, h⟩ := hs z; ⟨⟨i, x⟩, h⟩, continuous_sigma hc, isOpenMap_sigma.2 ho⟩
  exact hf.isQuotientMap.secondCountableTopology hf.isOpenMap

/-- **Memoir Theorem 1.6, second countability**, for every transition data. -/
theorem g1yc_theorem_1_6_sc [Countable κ] (hcov : G1ycCov Φ)
    (hSC : ∀ i, SecondCountableTopology (Φ i).O) (T : (g1ycUC Φ).TransitionData) :
    Theorem_1_6_sc (g1ycUC Φ) T (g1ycHB hcov) := by
  let _ := (basicOf (g1ycUC Φ) T).natTop (g1ycHB hcov)
  let S := {i : κ // ∃ α, Φ i ∈ (g1ycUC Φ).F α}
  let P : S → (g1ycUC Φ).Unif := fun i => ⟨Φ i.1, i.2⟩
  have : ∀ i : S, SecondCountableTopology (P i).1.O := fun i => hSC i.1
  refine g1yc_secondCountable_of_countable (f := fun i : S => fun q : (P i).1.O =>
      C.π ((P i).1.obj q))
    (fun i => ((basicOf (g1ycUC Φ) T).isOrbitChart_unif (g1ycHB hcov) (P i)).continuous)
    (fun i => ((basicOf (g1ycUC Φ) T).isOrbitChart_unif (g1ycHB hcov) (P i)).isOpenMap)
    fun z => ?_
  obtain ⟨α, rfl⟩ := C.toGroupoidStr.surjective_π z
  obtain ⟨i, q, h⟩ := hcov α
  exact ⟨⟨i, (Φ i).obj q, i, rfl, q, rfl⟩, q, (C.π_eq_π_iff.2 h).symm⟩

end Top

end GWMemoir
