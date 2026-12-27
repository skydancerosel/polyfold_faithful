import SFT.Building.MarksStable

/-!
# Degenerating surfaces in a uniformizing family

H. Hofer, K. Wysocki, E. Zehnder, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248, no. 1179, Theorems 2.2, 2.13, 2.19 and Appendix 5.2.
F. Bourgeois, Y. Eliashberg, H. Hofer, K. Wysocki, E. Zehnder, *Compactness results in Symplectic Field Theory*, Geometry & Topology 7 (2003), 799–888, Sections 4.5 and 7.3.

In [BEHWZ] the domains converge if there are diffeomorphisms for which the complex structures converge away from the nodes. For the charts one needs more: the surfaces are glued surfaces of the limit, with
complex structures which are constant on the discs. This file proves it for every degenerating family `GWMemoir.General.Degeneration` of constant arithmetic genus.

* `Degeneration.restrict`: the restriction of a degenerating family to a set of indices.
* `exists_params_tendsto`: convergence of classes in the space of stable surfaces gives parameters in a uniformizing family.
* **`exists_iso_centre`**: the limit of a degenerating family is isomorphic to the centre of a family which contains the surfaces, with the same convergence of points.
* **`exists_family_params`**: with marked points which make the limit stable, the surfaces are members of any uniformizing family with the limit as centre, with parameters which converge to `0`.
* **`exists_presentation`**: the same for surfaces without marked points and a limit which need not be stable.

The proof: marked points make the limit stable, and then also the surfaces of the family (`Degeneration.eventually_stable`). By the compactness of the space of stable surfaces of given type their classes
converge along the ultrafilter. The isomorphisms with the members of a uniformizing family of the limit class have a limit (`IsoData.exists_limit_iso`), which identifies the two limits.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General

noncomputable section

namespace SFT

variable {ι : Type} {𝒰 : Ultrafilter ι} {m : ℕ} {X : NodalSurface m}

/-! ## 1. Restriction to a set of indices -/

section Restrict

variable {G : ι → Prop}

/-- The ultrafilter on a set of indices which belongs to `𝒰`. -/
def subUltra (𝒰 : Ultrafilter ι) (hG : ∀ᶠ n in 𝒰, G n) : Ultrafilter {n // G n} :=
  𝒰.comap Subtype.val_injective (mem_of_superset hG fun n hn => ⟨⟨n, hn⟩, rfl⟩)

variable (hG : ∀ᶠ n in 𝒰, G n)

lemma map_subUltra : map Subtype.val (subUltra 𝒰 hG : Filter {n // G n}) = 𝒰 := by
  rw [subUltra, Ultrafilter.coe_comap]
  exact map_comap_of_mem (mem_of_superset hG fun n hn => ⟨⟨n, hn⟩, rfl⟩)

lemma eventually_sub {p : ι → Prop} : (∀ᶠ n : {n // G n} in subUltra 𝒰 hG, p n.1) ↔ ∀ᶠ n in 𝒰, p n := by
  conv_rhs => rw [← map_subUltra hG]
  exact eventually_map.symm

lemma tendsto_sub {A : Type*} {f : ι → A} {l : Filter A} : Tendsto (fun n : {n // G n} => f n.1) (subUltra 𝒰 hG) l ↔ Tendsto f 𝒰 l := by
  conv_rhs => rw [← map_subUltra hG]
  exact tendsto_map'_iff.symm

open Classical in
/-- A family on the set of indices, extended to all indices. -/
def extAll {T : ι → Type} [∀ n, Nonempty (T n)] (t : ∀ n : {n // G n}, T n.1) (n : ι) : T n := if h : G n then t ⟨n, h⟩ else Classical.arbitrary _

lemma extAll_val {T : ι → Type} [∀ n, Nonempty (T n)] (t : ∀ n : {n // G n}, T n.1) (n : {n // G n}) : extAll t n.1 = t n := dif_pos n.2

variable {𝒟 : SmallDiskStructure X} {Y : ι → NodalSurface m}

/-- **The restriction of a degenerating family** to a set of indices which belongs to the ultrafilter. -/
def _root_.GWMemoir.General.Degeneration.restrict (Φ : Degeneration 𝒰 𝒟 Y) (hG : ∀ᶠ n in 𝒰, G n) : Degeneration (subUltra 𝒰 hG) 𝒟 fun n : {n // G n} => Y n.1 where
  Lim t q := Φ.Lim (extAll t) q
  lim_congr h h' := Φ.lim_congr h ((eventually_sub hG).1 (h'.mono fun n hn => by rw [extAll_val, extAll_val, hn]))
  lim_unique := Φ.lim_unique
  lim_notMem := Φ.lim_notMem
  coord := Φ.coord
  coords q n := Φ.coords q n.1
  coord_hol := Φ.coord_hol
  coords_hol q hq := (eventually_sub hG).2 (Φ.coords_hol q hq)
  lim_coords q hq z hz ζ hζ := by
    refine Φ.lim_congr (Φ.lim_coords q hq z hz (extAll (T := fun _ => ℂ) ζ) ((tendsto_sub hG).1 (hζ.congr fun n => (extAll_val (T := fun _ => ℂ) ζ n).symm))) ?_
    exact (eventually_sub hG).1 (Eventually.of_forall fun n => by
      rw [extAll_val (T := fun _ => ℂ)]; exact (extAll_val (T := fun n => (Y n).S) (fun n : {n // G n} => (Φ.coords q n.1).symm (ζ n)) n).symm)
  coords_lim q hq z hz t ht := by
    obtain ⟨h1, h2⟩ := Φ.coords_lim q hq z hz _ ht
    exact ⟨((eventually_sub hG).2 h1).mono fun n hn => by rwa [extAll_val] at hn, ((tendsto_sub hG).2 h2).congr fun n => by rw [extAll_val]⟩
  c x n := Φ.c x n.1
  W x n := Φ.W x n.1
  c_partner x n := Φ.c_partner x n.1
  c_lim x := (tendsto_sub hG).2 (Φ.c_lim x)
  W_hol x := (eventually_sub hG).2 (Φ.W_hol x)
  W_target x := (eventually_sub hG).2 (Φ.W_target x)
  W_partner x := (eventually_sub hG).2 (Φ.W_partner x)
  W_disjoint x y := (eventually_sub hG).2 (Φ.W_disjoint x y)
  W_nodes := (eventually_sub hG).2 Φ.W_nodes
  lim_W x z hz hz1 ζ hζ := by
    refine Φ.lim_congr (Φ.lim_W x z hz hz1 (extAll (T := fun _ => ℂ) ζ) ((tendsto_sub hG).1 (hζ.congr fun n => (extAll_val (T := fun _ => ℂ) ζ n).symm))) ?_
    exact (eventually_sub hG).1 (Eventually.of_forall fun n => by
      rw [extAll_val (T := fun _ => ℂ)]; exact (extAll_val (T := fun n => (Y n).S) (fun n : {n // G n} => (Φ.W x n.1).symm (ζ n)) n).symm)
  W_lim x z hz hz1 t ht := by
    obtain ⟨h1, h2⟩ := Φ.W_lim x z hz hz1 _ ht
    exact ⟨((eventually_sub hG).2 h1).mono fun n hn => by rwa [extAll_val] at hn, ((tendsto_sub hG).2 h2).congr fun n => by rw [extAll_val]⟩
  lim_or_esc t := by
    refine (Φ.lim_or_esc (extAll t)).imp id fun ⟨x, h1, h2, h3⟩ => ⟨x, ?_, ?_, ?_⟩
    · exact ((eventually_sub hG).2 h1).mono fun n hn => by rwa [extAll_val] at hn
    · exact ((tendsto_sub hG).2 h2).congr fun n => by rw [extAll_val]
    · exact ((tendsto_sub hG).2 h3).congr fun n => by rw [extAll_val]
  not_lim_esc t q x ht := fun ⟨h1, h2, h3⟩ => Φ.not_lim_esc _ q x ht ⟨(eventually_sub hG).1 (h1.mono fun n hn => by rwa [extAll_val]),
    (tendsto_sub hG).1 (h2.congr fun n => by rw [extAll_val]), (tendsto_sub hG).1 (h3.congr fun n => by rw [extAll_val])⟩
  lim_marked i := Φ.lim_congr (Φ.lim_marked i) ((eventually_sub hG).1 (Eventually.of_forall fun n => (extAll_val (T := fun n => (Y n).S) (fun n => (Y n.1).marked i) n).symm))

end Restrict

/-! ## 2. Parameters in a uniformizing family -/

section Params

variable {L : Type}

/-- The class of the centre of a uniformizing family. -/
theorem cls_zero {κ : GluingProfile} {α : MarkedSurface L} {F : LocalFamily α} (h : IsUniformizing κ F) (hα : α.Admissible) (hst : α.IsStable) :
    F.cls κ h.adm h.stable 0 = Moduli.mk α hα hst := Moduli.mk_eq_iff.2 ⟨(F.isoZero κ).symm⟩

/-- **Classes which converge to the class of the centre are classes of members of the family**, with parameters which converge to `0`. -/
theorem exists_params_tendsto {κ : GluingProfile} {α : MarkedSurface L} {F : LocalFamily α} (h : IsUniformizing κ F) [T2Space (Moduli L)] {x : ι → Moduli L}
    (hx : Tendsto x 𝒰 (𝓝 (F.cls κ h.adm h.stable 0))) : ∃ o : ι → F.O, Tendsto o 𝒰 (𝓝 0) ∧ ∀ᶠ n in 𝒰, F.cls κ h.adm h.stable (o n) = x n := by
  classical
  set f := F.cls κ h.adm h.stable
  -- a point of the fibre which is almost nearest to the centre
  have key : ∀ y : Moduli L, ∃ o : F.O, (y ∈ range f → f o = y) ∧ ∀ o', f o' = y → dist o 0 ≤ 2 * dist o' 0 := fun y => by
    by_cases hy : y ∈ range f
    swap
    · exact ⟨0, fun h => absurd h hy, fun o' ho' => absurd ⟨o', ho'⟩ hy⟩
    by_cases h0 : f 0 = y
    · exact ⟨0, fun _ => h0, fun o' _ => by rw [dist_self]; positivity⟩
    have h1 : IsClosed (f ⁻¹' {y}) := isClosed_singleton.preimage h.continuous
    have h2 : (f ⁻¹' {y}).Nonempty := hy
    have h3 : 0 < infDist 0 (f ⁻¹' {y}) := (h1.notMem_iff_infDist_pos h2).1 h0
    obtain ⟨o, ho, hlt⟩ := (infDist_lt_iff h2).1 (by linarith : infDist 0 (f ⁻¹' {y}) < 2 * infDist 0 (f ⁻¹' {y}))
    exact ⟨o, fun _ => ho, fun o' ho' => by rw [dist_comm o, dist_comm o']; linarith [infDist_le_dist_of_mem (x := (0 : F.O)) (show o' ∈ f ⁻¹' {y} from ho')]⟩
  choose r hr1 hr2 using key
  have hev : ∀ ε > 0, ∀ᶠ n in 𝒰, ∃ o', f o' = x n ∧ dist o' 0 < ε := fun ε hε => by
    have h1 : f '' ball 0 ε ∈ 𝓝 (f 0) := (h.isOpenMap _ isOpen_ball).mem_nhds ⟨0, mem_ball_self hε, rfl⟩
    exact (hx.eventually_mem h1).mono fun n ⟨o', ho', e⟩ => ⟨o', e, ho'⟩
  refine ⟨fun n => r (x n), Metric.tendsto_nhds.2 fun ε hε => (hev (ε / 2) (half_pos hε)).mono fun n ⟨o', e, hd⟩ => ?_, (hev 1 one_pos).mono fun n ⟨o', e, _⟩ => hr1 _ ⟨o', e⟩⟩
  linarith [hr2 _ o' e]

end Params

/-! ## 3. Comparison of a degenerating family with a uniformizing family -/

section Compare

variable {𝒟 : SmallDiskStructure X} {Y : ι → NodalSurface m} {β : MarkedSurface (Fin m)} {κ : GluingProfile} {F : LocalFamily β} {o : ι → F.O}

lemma marks_ofOrdered (Z : NodalSurface m) : (MarkedSurface.ofOrdered Z).marks = range Z.marked := by
  ext y
  constructor
  · intro hy; obtain ⟨i, hi⟩ := mem_iUnion.1 hy; exact ⟨i, (mem_singleton_iff.1 hi).symm⟩
  · rintro ⟨i, rfl⟩; exact mem_iUnion.2 ⟨i, rfl⟩

/-- **The comparison.** Let `Y_n` degenerate to `X`, which has no unstable components, and let `Y_n` be isomorphic to the members with the parameters `o_n → 0` of a family with the stable centre `β`.
Then `X` is isomorphic to `β`, and the points of `Y_n` which converge to a point of `X` are given by points of `β` which converge to the image of this point. -/
theorem exists_iso_centre (hst : ∀ x, ¬ X.IsUnstableComponent x) (Φ : Degeneration 𝒰 𝒟 Y) (hβ : β.Admissible) (hstβ : β.IsStable) (ho : Tendsto o 𝒰 (𝓝 0))
    (ψ : ∀ n, MarkedSurface.Iso (F.surf κ (o n)) (MarkedSurface.ofOrdered (Y n))) :
    ∃ g : MarkedSurface.Iso (MarkedSurface.ofOrdered X) β, (∀ t q, Φ.Lim t q → ∃ p : ι → β.X.S, Tendsto p 𝒰 (𝓝 (g.φ q)) ∧ ∀ᶠ n in 𝒰, t n = (ψ n).φ (F.𝒟.proj (F.c κ (o n)) (p n))) ∧
      ∀ (p : ι → β.X.S) (q : X.S), q ∉ nodalPts X → Tendsto p 𝒰 (𝓝 (g.φ q)) → Φ.Lim (fun n => (ψ n).φ (F.𝒟.proj (F.c κ (o n)) (p n))) q := by
  -- every label belongs to one marked point
  have hinj : ∀ n, InjOn (F.𝒟.proj (F.c κ (o n))) β.marks := fun n => MarkedSurface.injOn_marks F.off_marks
  have h1 : ∀ i, ∃ y, β.P i = {y} := fun i => by
    obtain ⟨n⟩ := 𝒰.neBot.nonempty
    have h2 : (ψ n).φ '' (F.𝒟.proj (F.c κ (o n)) '' β.P i) = {(Y n).marked i} := (ψ n).2 i
    obtain ⟨_, ⟨y, hy, rfl⟩, e⟩ : (Y n).marked i ∈ (ψ n).φ '' (F.𝒟.proj (F.c κ (o n)) '' β.P i) := by rw [h2]; rfl
    refine ⟨y, eq_singleton_iff_unique_mem.2 ⟨hy, fun y' hy' => ?_⟩⟩
    have h3 : (ψ n).φ (F.𝒟.proj (F.c κ (o n)) y') = (Y n).marked i := by
      have : (ψ n).φ (F.𝒟.proj (F.c κ (o n)) y') ∈ ({(Y n).marked i} : Set (Y n).S) := h2 ▸ mem_image_of_mem _ (mem_image_of_mem _ hy')
      exact this
    exact hinj n (mem_iUnion_of_mem i hy') (mem_iUnion_of_mem i hy) ((ψ n).φ.injective (h3.trans e.symm))
  choose y hy using h1
  have hym : ∀ i, y i ∈ β.marks := fun i => mem_iUnion.2 ⟨i, by rw [hy]; rfl⟩
  have hyi : Injective y := fun i j h => by
    by_contra hne
    exact Set.disjoint_left.1 (hβ.disjoint i j hne) (by rw [hy]; rfl : y i ∈ β.P i) (by rw [hy, h]; rfl)
  have hyn : ∀ i, ∀ p ∈ β.X.nodes, y i ∉ p := fun i p hp h => Set.disjoint_left.1 hβ.off_nodes (hym i) ⟨p, hp, h⟩
  have hyo : ∀ i, y i ∉ F.𝒟.union := fun i h => Set.disjoint_left.1 F.off_marks h (hym i)
  have hyr : range y = β.marks := by
    ext p
    constructor
    · rintro ⟨i, rfl⟩; exact hym i
    · intro hp; obtain ⟨i, hi⟩ := mem_iUnion.1 hp; rw [hy] at hi; exact ⟨i, hi.symm⟩
  let X' : NodalSurface m := β.X.setMarked y hyi hyn
  let 𝒟' : SmallDiskStructure X' := F.𝒟.withMarks y hyi hyn hyo
  have hc : Tendsto (fun n => F.c κ (o n)) 𝒰 (𝓝 (0 : PlumbingPar β.X)) := by
    have h2 := ((F.continuous_c κ).tendsto 0).comp ho
    rwa [show F.c κ 0 = 0 from κ.par_zero] at h2
  have hv : Tendsto (fun n => (o n).1.2) 𝒰 (𝓝 0) := ((continuous_snd.comp continuous_subtype_val).tendsto (0 : F.O)).comp ho
  have hk : Tendsto (fun n => F.𝔡.j (o n).1.2) 𝒰 (𝓝 β.X.j) := by
    have h2 := (F.𝔡.smooth 0 F.𝔡.zero_mem).continuousAt.tendsto.comp hv
    rwa [F.𝔡.j_zero] at h2
  obtain ⟨Φ', hL, -, -⟩ := exists_gluedDegeneration (𝒰 := 𝒰) (X := X') (𝒟 := 𝒟') (c := (0 : PlumbingPar β.X)) (cc := fun n => F.c κ (o n)) (k := β.X.j) (kk := fun n => F.𝔡.j (o n).1.2)
    SmallDiskStructure.agreesOn_j (fun n => F.agreesOn (o n)) hc (chartsConverge_of_tendsto hk)
  have hyψ : ∀ n i, (ψ n).φ (F.𝒟.proj (F.c κ (o n)) (y i)) = (Y n).marked i := fun n i => by
    have h2 : (ψ n).φ '' (F.𝒟.proj (F.c κ (o n)) '' β.P i) = {(Y n).marked i} := (ψ n).2 i
    have h3 : (ψ n).φ (F.𝒟.proj (F.c κ (o n)) (y i)) ∈ ({(Y n).marked i} : Set (Y n).S) :=
      h2 ▸ mem_image_of_mem _ (mem_image_of_mem _ (by rw [hy]; rfl))
    exact h3
  let e : ∀ n, (𝒟'.glueC (F.c κ (o n)) (F.𝔡.j (o n).1.2) (F.agreesOn (o n))).Iso (Y n) := fun n => ⟨(ψ n).φ, (ψ n).1.holo, hyψ n, (ψ n).1.nodes⟩
  have hst' : ∀ x, ¬ X'.IsUnstableComponent x := fun x hx => by
    have h2 : IsUnstableWith β.X (range y) x := hx
    rw [hyr] at h2
    exact hasStableComponents_of_isStable hβ hstβ x h2
  let e₀ : X'.Iso (𝒟'.glueC (0 : PlumbingPar β.X) β.X.j SmallDiskStructure.agreesOn_j) := SmallDiskStructure.glueZeroIso (X := X') (𝒟 := 𝒟') (k := X'.j) SmallDiskStructure.agreesOn_j
  let I : IsoData Φ Φ' (fun _ _ => ()) (fun _ => ()) (fun _ _ => ()) fun _ => () :=
    { φ := fun n => (e n).symm
      comm := Eventually.of_forall fun _ _ => rfl
      maps := ⟨continuous_const, fun _ _ _ => tendsto_const_nhds, fun _ _ _ => tendsto_const_nhds⟩
      maps' := ⟨continuous_const, fun _ _ _ => tendsto_const_nhds, fun _ _ _ => tendsto_const_nhds⟩
      stable := fun p hp => absurd hp (hst p)
      stable' := StableWith.of_iso e₀ (u := fun _ => ()) (fun p hp => absurd hp (hst' p)) fun _ => rfl }
  obtain ⟨φ₀, -, h3, -⟩ := I.exists_limit_iso
  let g : X.Iso X' := φ₀.trans e₀.symm
  have hg : ∀ q, 𝒟'.proj (0 : PlumbingPar β.X) (g.φ q) = φ₀.φ q := fun q => e₀.φ.apply_symm_apply _
  refine ⟨⟨⟨g.φ, g.holo, fun i => i.elim0, g.nodes⟩, fun l => ?_⟩, fun t q ht => ?_, fun p q hq hp => ?_⟩
  · change g.φ '' {X.marked l} = β.P l
    rw [image_singleton, g.marked, hy]; rfl
  · have h4 := (hL _ _).1 (h3 t q ht)
    rw [← hg q] at h4
    obtain ⟨p, hp, h5⟩ := GluedLim.exists_lift hc (fun x hx => absurd rfl hx) h4
    exact ⟨p, hp, h5.mono fun n hn => ((e n).φ.apply_symm_apply (t n)).symm.trans (congrArg (e n).φ hn)⟩
  · -- the converse, by the inverse isomorphisms
    have hgq : g.φ q ∉ nodalPts X' := fun h => hq ((mem_nodalPts_iso g).1 h)
    have h4 : Φ'.Lim (fun n => 𝒟'.proj (F.c κ (o n)) (p n)) (φ₀.φ q) :=
      (hL _ _).2 ⟨g.φ q, fun x hx => absurd rfl hx, hgq, hg q, p, hp, Eventually.of_forall fun _ => rfl⟩
    obtain ⟨φ₁, -, h5, -⟩ := I.symm.exists_limit_iso
    have h6 : Φ.Lim (fun n => (e n).φ (𝒟'.proj (F.c κ (o n)) (p n))) (φ₁.φ (φ₀.φ q)) := h5 _ _ h4
    have h7 := h3 _ _ h6
    have h8 : φ₀.φ (φ₁.φ (φ₀.φ q)) = φ₀.φ q := Φ'.lim_unique (Φ'.lim_congr h7 (Eventually.of_forall fun n => (e n).φ.symm_apply_apply _)) h4
    rw [φ₀.φ.injective h8] at h6
    exact h6

/-- The comparison, if the surfaces are isomorphic for large `n`. -/
theorem exists_iso_centre' (hst : ∀ x, ¬ X.IsUnstableComponent x) (Φ : Degeneration 𝒰 𝒟 Y) (hβ : β.Admissible) (hstβ : β.IsStable) (ho : Tendsto o 𝒰 (𝓝 0))
    (h : ∀ᶠ n in 𝒰, Nonempty (MarkedSurface.Iso (F.surf κ (o n)) (MarkedSurface.ofOrdered (Y n)))) :
    ∃ (g : MarkedSurface.Iso (MarkedSurface.ofOrdered X) β) (ψ : ∀ n, (F.surf κ (o n)).X.S → (Y n).S),
      (∀ᶠ n in 𝒰, ∃ e : MarkedSurface.Iso (F.surf κ (o n)) (MarkedSurface.ofOrdered (Y n)), ∀ p, e.φ p = ψ n p) ∧
      (∀ t q, Φ.Lim t q → ∃ p : ι → β.X.S, Tendsto p 𝒰 (𝓝 (g.φ q)) ∧ ∀ᶠ n in 𝒰, t n = ψ n (F.𝒟.proj (F.c κ (o n)) (p n))) ∧
      ∀ (p : ι → β.X.S) (q : X.S), q ∉ nodalPts X → Tendsto p 𝒰 (𝓝 (g.φ q)) → Φ.Lim (fun n => ψ n (F.𝒟.proj (F.c κ (o n)) (p n))) q := by
  classical
  have ho' : Tendsto (fun n : {n // Nonempty (MarkedSurface.Iso (F.surf κ (o n)) (MarkedSurface.ofOrdered (Y n)))} => o n.1) (subUltra 𝒰 h) (𝓝 0) := (tendsto_sub h).2 ho
  obtain ⟨g, h1, h2⟩ := exists_iso_centre (κ := κ) hst (Φ.restrict h) hβ hstβ ho' fun n => n.2.some
  let ψ : ∀ n, (F.surf κ (o n)).X.S → (Y n).S := fun n => if h : Nonempty (MarkedSurface.Iso (F.surf κ (o n)) (MarkedSurface.ofOrdered (Y n))) then fun p => h.some.φ p else fun _ => Classical.arbitrary _
  have hψ : ∀ (n) (h : Nonempty (MarkedSurface.Iso (F.surf κ (o n)) (MarkedSurface.ofOrdered (Y n)))) p, ψ n p = h.some.φ p := fun n h p => congrFun (dif_pos h) p
  have hne : Nonempty β.X.S := inferInstance
  refine ⟨g, ψ, h.mono fun n hn => ⟨hn.some, fun p => (hψ n hn p).symm⟩, fun t q ht => ?_, fun p q hq hp => ?_⟩
  · obtain ⟨p, hp, h3⟩ := h1 (fun n => t n.1) q (Φ.lim_congr ht ((eventually_sub h).1 (Eventually.of_forall fun n => (extAll_val (T := fun n => (Y n).S) (fun n => t n.1) n).symm)))
    refine ⟨extAll (T := fun _ => β.X.S) p, (tendsto_sub h).1 (hp.congr fun n => (extAll_val (T := fun _ => β.X.S) p n).symm), (eventually_sub h).1 (h3.mono fun n hn => ?_)⟩
    exact (hn.trans (hψ n.1 n.2 _).symm).trans (congrArg (fun y => ψ n.1 (F.𝒟.proj (F.c κ (o n.1)) y)) (extAll_val (T := fun _ => β.X.S) p n).symm)
  · refine Φ.lim_congr (h2 (fun n => p n.1) q hq ((tendsto_sub h).2 hp)) ((eventually_sub h).1 (Eventually.of_forall fun n => ?_))
    refine Eq.trans ?_ (hψ n.1 n.2 _).symm
    exact extAll_val (T := fun n => (Y n).S) (fun n : {n // Nonempty (MarkedSurface.Iso (F.surf κ (o n)) (MarkedSurface.ofOrdered (Y n)))} => n.2.some.φ (F.𝒟.proj (F.c κ (o n.1)) (p n.1))) n

/-- **Degenerating surfaces are members of a uniformizing family.** Let `Y_n`, with at least one marked point and constant arithmetic genus, degenerate to `X`, a surface without unstable components.
Let `F` be a uniformizing family with the centre `X`, for example with the good deformation and the small disk structure of Theorem 2.13. For large `n` there are parameters `o_n = (a_n, v_n) → 0` in `F` and
isomorphisms `ψ_n` of the glued surfaces `(S_{a_n}, j(a_n, v_n))` with `Y_n`, and `t_n → q` in the sense of the degenerating family if and only if `t_n = ψ_n[p_n]` for large `n`, with `p_n → q`. -/
theorem exists_family_params (hm : 0 < m) (hst : ∀ x, ¬ X.IsUnstableComponent x) (Φ : Degeneration 𝒰 𝒟 Y) {a : ℤ} (ha : ∀ᶠ n in 𝒰, (Y n).arithGenus = a)
    {F : LocalFamily (MarkedSurface.ofOrdered X)} (hF : IsUniformizing κ F) :
    ∃ (o : ι → F.O) (ψ : ∀ n, (F.surf κ (o n)).X.S → (Y n).S), Tendsto o 𝒰 (𝓝 0) ∧
      (∀ᶠ n in 𝒰, ∃ e : MarkedSurface.Iso (F.surf κ (o n)) (MarkedSurface.ofOrdered (Y n)), ∀ p, e.φ p = ψ n p) ∧
      (∀ t q, Φ.Lim t q → ∃ p : ι → X.S, Tendsto p 𝒰 (𝓝 q) ∧ ∀ᶠ n in 𝒰, t n = ψ n (F.𝒟.proj (F.c κ (o n)) (p n))) ∧
      ∀ (p : ι → X.S) (q : X.S), q ∉ nodalPts X → Tendsto p 𝒰 (𝓝 q) → Φ.Lim (fun n => ψ n (F.𝒟.proj (F.c κ (o n)) (p n))) q := by
  classical
  have := t2Space_moduli (Fin m)
  have hsc : ∀ Z : NodalSurface m, (∀ x, ¬ Z.IsUnstableComponent x) → (MarkedSurface.ofOrdered Z).IsStable := fun Z h =>
    MarkedSurface.isStable_of_components (MarkedSurface.admissible_ofOrdered Z) fun x hx => h x (by rw [marks_ofOrdered] at hx; exact hx)
  let α : MarkedSurface (Fin m) := MarkedSurface.ofOrdered X
  have hadm : α.Admissible := MarkedSurface.admissible_ofOrdered X
  have hstα : α.IsStable := hsc X hst
  have hgood : ∀ᶠ n in 𝒰, (∀ x, ¬ (Y n).IsUnstableComponent x) ∧ (Y n).arithGenus = a := (Φ.eventually_stable hm hst).and ha
  let x : ι → Moduli (Fin m) := fun n => if h : ∀ x, ¬ (Y n).IsUnstableComponent x then Moduli.mk _ (MarkedSurface.admissible_ofOrdered (Y n)) (hsc _ h) else Moduli.mk α hadm hstα
  have hx : ∀ n (h : ∀ x, ¬ (Y n).IsUnstableComponent x), x n = Moduli.mk _ (MarkedSurface.admissible_ofOrdered (Y n)) (hsc _ h) := fun n h => dif_pos h
  -- the classes of the `Y_n` have a limit
  have hcpt : IsCompact (typeSet (L := Fin m) a fun _ => 1) := isCompact_typeSet_moduli a _
  obtain ⟨b, -, hb⟩ := hcpt.ultrafilter_le_nhds (𝒰.map x) (by
    rw [le_principal_iff, Ultrafilter.mem_coe, Ultrafilter.mem_map]
    exact hgood.mono fun n hn => ⟨_, _, _, hx n hn.1, hn.2, fun l => ncard_singleton _⟩)
  have hb' : Tendsto x 𝒰 (𝓝 b) := hb
  obtain ⟨β, hβ, hstβ, rfl⟩ := b.exists_rep
  -- parameters for a family with a given centre
  have key : ∀ {β : MarkedSurface (Fin m)} {κ : GluingProfile} {F : LocalFamily β} (hF : IsUniformizing κ F) (hβ : β.Admissible) (hstβ : β.IsStable), Tendsto x 𝒰 (𝓝 (Moduli.mk β hβ hstβ)) →
      ∃ o : ι → F.O, Tendsto o 𝒰 (𝓝 0) ∧ ∀ᶠ n in 𝒰, Nonempty (MarkedSurface.Iso (F.surf κ (o n)) (MarkedSurface.ofOrdered (Y n))) := fun hF hβ hstβ h => by
    rw [← cls_zero hF hβ hstβ] at h
    obtain ⟨o, h1, h2⟩ := exists_params_tendsto hF h
    exact ⟨o, h1, (h2.and hgood).mono fun n hn => Moduli.mk_eq_iff.1 (hn.1.trans (hx n hn.2.1))⟩
  -- the limit is the class of `X`
  obtain ⟨F', hF'⟩ := hasUniversalFamilies (Fin m) .exponential β hβ hstβ
  obtain ⟨o', h1, h2⟩ := key hF'.toIsUniformizing hβ hstβ hb'
  obtain ⟨g', -⟩ := exists_iso_centre' hst Φ hβ hstβ h1 h2
  have e : Moduli.mk β hβ hstβ = Moduli.mk α hadm hstα := (Moduli.mk_eq_iff.2 ⟨g'⟩).symm
  rw [e] at hb'
  obtain ⟨o, h3, h4⟩ := key hF hadm hstα hb'
  obtain ⟨g, ψ, h5, h6, h7⟩ := exists_iso_centre' hst Φ hadm hstα h3 h4
  -- the automorphism `g` is removed by its action on the parameters
  let γ : α.Aut := ⟨g.1, g.2⟩
  have hγ : ∀ q, (γ⁻¹).1.φ (g.φ q) = q := fun q => g.φ.symm_apply_apply q
  have hc : Tendsto (fun n => F.c κ (o n)) 𝒰 (𝓝 (0 : PlumbingPar α.X)) := by
    have h2 := ((F.continuous_c κ).tendsto 0).comp h3
    rwa [show F.c κ 0 = 0 from κ.par_zero] at h2
  have hdom : ∀ {p : ι → X.S} {q : X.S}, q ∉ nodalPts X → Tendsto p 𝒰 (𝓝 (g.φ q)) → ∀ᶠ n in 𝒰, p n ∈ F.𝒟.dom (F.c κ (o n)) := fun {p q} hq hp =>
    mem_dom_of_tendsto (X := α.X) (𝒟 := F.𝒟) hc hp (fun x hx => absurd rfl hx) fun h => hq ((mem_nodalPts_iso g.1).1 h)
  let ψ₁ : ∀ n, (F.surf κ (γ⁻¹ • o n)).X.S → (Y n).S := fun n p => ψ n ((F.canon κ γ⁻¹ (o n)).symm.φ p)
  have hψ : ∀ n p, p ∈ F.𝒟.dom (F.c κ (o n)) → ψ₁ n (F.𝒟.proj (F.c κ (γ⁻¹ • o n)) ((γ⁻¹).1.φ p)) = ψ n (F.𝒟.proj (F.c κ (o n)) p) := fun n p hp =>
    congrArg (ψ n) ((congrArg (F.canon κ γ⁻¹ (o n)).symm.φ (F.canon_proj κ γ⁻¹ (o n) hp).symm).trans (MarkedSurface.Iso.symm_apply_apply _ _))
  have ho₁ : Tendsto (fun n => γ⁻¹ • o n) 𝒰 (𝓝 (0 : F.O)) := by
    have := ((F.continuous_smul γ⁻¹).tendsto 0).comp h3
    rwa [F.smul_zero'] at this
  refine ⟨fun n => γ⁻¹ • o n, ψ₁, ho₁, h5.mono fun n ⟨e, he⟩ => ⟨(F.canon κ γ⁻¹ (o n)).symm.trans e, fun p => he _⟩, fun t q ht => ?_, fun p q hq hp => ?_⟩
  · obtain ⟨p, hp, h8⟩ := h6 t q ht
    refine ⟨fun n => (γ⁻¹).1.φ (p n), ?_, ?_⟩
    · have := ((γ⁻¹).1.φ.continuous.tendsto (g.φ q)).comp hp
      exact this.trans_eq (congrArg 𝓝 (hγ q))
    · filter_upwards [h8, hdom (Φ.lim_notMem ht) hp] with n k1 k2 using k1.trans (hψ n _ k2).symm
  · have hp' : Tendsto (fun n => g.φ (p n)) 𝒰 (𝓝 (g.φ q)) := (g.φ.continuous.tendsto q).comp hp
    refine Φ.lim_congr (h7 _ q hq hp') ?_
    filter_upwards [hdom hq hp'] with n k1
    exact (hψ n _ k1).symm.trans (congrArg (fun y => ψ₁ n (F.𝒟.proj (F.c κ (γ⁻¹ • o n)) y)) (hγ (p n)))

end Compare

/-! ## 4. Surfaces without marked points -/

section Unmarked

variable {X : NodalSurface 0} {𝒟 : SmallDiskStructure X} {Y : ι → NodalSurface 0}

/-- There are any number of points which are not nodal. -/
lemma exists_embedding_not_nodal (Z : NodalSurface 0) (m : ℕ) : ∃ ν : Fin m ↪ Z.S, ∀ i, ν i ∉ nodalPts Z := by
  have h1 : (nodalPts Z)ᶜ.Infinite := by
    have h2 : (univ : Set Z.S).Infinite := infinite_of_mem_nhds (Classical.arbitrary Z.S) univ_mem
    rw [compl_eq_univ_sdiff]; exact h2.sdiff (finite_nodalPts Z)
  exact ⟨Fin.valEmbedding.trans ((h1.natEmbedding _).trans (Function.Embedding.subtype _)), fun i => (h1.natEmbedding _ i.1).2⟩

/-- Marked points of `Y_n` which converge to given marked points of `X`. -/
theorem exists_marks_tendsto (Φ : Degeneration 𝒰 𝒟 Y) {m : ℕ} (μ : Fin m ↪ X.S) (h : ∀ i, μ i ∉ nodalPts X) :
    ∃ ν : ∀ n, Fin m ↪ (Y n).S, (∀ n i, ν n i ∉ nodalPts (Y n)) ∧ ∀ i, Φ.Lim (fun n => ν n i) (μ i) := by
  classical
  let s : Fin m → ∀ n, (Y n).S := fun i n => (Φ.coords (μ i) n).symm 0
  have hs : ∀ i, Φ.Lim (s i) (μ i) := fun i => Φ.lim_coord_self (h i)
  have h1 : ∀ᶠ n in 𝒰, (Injective fun i => s i n) ∧ ∀ i, s i n ∉ nodalPts (Y n) := by
    refine Eventually.and ?_ (eventually_all.2 fun i => Ultrafilter.eventually_not.2 fun hc => Φ.not_lim_of_nodal hc _ (hs i))
    have h2 : ∀ᶠ n in 𝒰, ∀ i j, i ≠ j → s i n ≠ s j n := eventually_all.2 fun i => eventually_all.2 fun j => by
      by_cases hij : i = j
      · exact Eventually.of_forall fun n hne => absurd hij hne
      · refine (Ultrafilter.eventually_not.2 fun hc => ?_).mono fun n hn _ => hn
        exact hij (μ.injective (Φ.lim_unique (Φ.lim_congr (hs i) hc) (hs j)))
    exact h2.mono fun n hn i j e => by by_contra hne; exact hn i j hne e
  choose ν₀ hν₀ using fun n => exists_embedding_not_nodal (Y n) m
  let ν : ∀ n, Fin m ↪ (Y n).S := fun n => if h : (Injective fun i => s i n) ∧ ∀ i, s i n ∉ nodalPts (Y n) then ⟨fun i => s i n, h.1⟩ else ν₀ n
  have hν : ∀ n (h : (Injective fun i => s i n) ∧ ∀ i, s i n ∉ nodalPts (Y n)), ν n = ⟨fun i => s i n, h.1⟩ := fun n h => dif_pos h
  refine ⟨ν, fun n i => ?_, fun i => Φ.lim_congr (hs i) (h1.mono fun n hn => by rw [hν n hn]; rfl)⟩
  by_cases h' : (Injective fun i => s i n) ∧ ∀ i, s i n ∉ nodalPts (Y n)
  · rw [hν n h']; exact h'.2 i
  · rw [show ν n = ν₀ n from dif_neg h']; exact hν₀ n i

/-- **Degenerating surfaces are glued surfaces.** Let noded surfaces `Y_n` of constant arithmetic genus degenerate to a noded surface `X`, not necessarily stable, and let `G` be a finite set of points
outside of the closed discs. There are marked points `μ ⊇ G` which make `X` stable, a uniformizing family `F` with the centre `(X, μ)`, parameters `o_n = (a_n, v_n) → 0` and, for large `n`, isomorphisms `ψ_n`
from the glued surfaces `(S_{a_n}, j(a_n, v_n))` to `Y_n`; here `j(a_n, v_n)` is equal to `j` on the discs of `F`. The convergence of points in the degenerating family is the convergence in `X` of the points
of the glued surfaces. -/
theorem exists_presentation (Φ : Degeneration 𝒰 𝒟 Y) {a : ℤ} (ha : ∀ᶠ n in 𝒰, (Y n).arithGenus = a) {G : Set X.S} (hG : G.Finite) (hG' : ∀ x, Disjoint G (𝒟.cdisk x 1)) :
    ∃ (m : ℕ) (μ : Fin m ↪ X.S) (h : ∀ i, μ i ∉ nodalPts X) (F : LocalFamily (MarkedSurface.ofOrdered (withMarks X μ h))) (o : ι → F.O) (ψ : ∀ n, (F.surf .exponential (o n)).X.S → (Y n).S),
      G ⊆ range μ ∧ (∀ x, ¬ (withMarks X μ h).IsUnstableComponent x) ∧ IsUniversalFamily .exponential F ∧ Tendsto o 𝒰 (𝓝 0) ∧
      (∀ᶠ n in 𝒰, ∃ e : (F.surf .exponential (o n)).X.Iso (Y n), ∀ p, e.φ p = ψ n p) ∧
      (∀ t q, Φ.Lim t q → ∃ p : ι → X.S, Tendsto p 𝒰 (𝓝 q) ∧ ∀ᶠ n in 𝒰, t n = ψ n (F.𝒟.proj (F.c .exponential (o n)) (p n))) ∧
      ∀ (p : ι → X.S) (q : X.S), q ∉ nodalPts X → Tendsto p 𝒰 (𝓝 q) → Φ.Lim (fun n => ψ n (F.𝒟.proj (F.c .exponential (o n)) (p n))) q := by
  obtain ⟨m, hm, μ, h, h', hGμ, hst⟩ := exists_marks 𝒟 hG hG'
  obtain ⟨ν, hν, hl⟩ := exists_marks_tendsto Φ μ h
  have hadm := MarkedSurface.admissible_ofOrdered (withMarks X μ h)
  have hstα : (MarkedSurface.ofOrdered (withMarks X μ h)).IsStable := MarkedSurface.isStable_of_components hadm fun x hx => hst x (by rw [marks_ofOrdered] at hx; exact hx)
  obtain ⟨F, hF⟩ := hasUniversalFamilies (Fin m) .exponential _ hadm hstα
  obtain ⟨o, ψ, h1, h2, h3, h4⟩ := exists_family_params hm hst (degenWithMarks (h := h) (h' := h') Φ ν hν hl) (a := a) ha hF.toIsUniformizing
  exact ⟨m, μ, h, F, o, ψ, hGμ, hst, hF, h1, h2.mono fun n ⟨e, he⟩ => ⟨⟨e.φ, e.1.holo, fun i => i.elim0, e.1.nodes⟩, he⟩, h3, h4⟩

end Unmarked

end SFT
