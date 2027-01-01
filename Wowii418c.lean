import Mathlib

/-!
# Conjecture 418c of "Written on the Wall II" (Graffiti.pc, 8 December 2010)

The conjecture: for a connected graph `G` on `n > 3` vertices, with `A` the set of
vertices of minimum degree,

  `i(G) ≤ α(G[V ∖ A]) + |E(G[N(A)])| + |A ∩ I_c|`.

The list does not define `I_c`.  Two natural readings are
* a critical independent set (in particular a maximum critical independent set), and
* the independence core, i.e. the intersection of all maximum independent sets.

`theorem1` is a common strengthening of both: `I_c` is replaced by `ker G`, the intersection of all
critical independent sets, for every finite graph `G` and every set `A` of vertices.
`corollary2` deduces the bound for both readings of `I_c`, again for every `G` and `A`.
`conjecture418c_critical` and `conjecture418c_core` are the conjecture as listed.

The bound with the independence core, for every `G` and `A`, was proved earlier by S. Dubey
(worklog of 23 July 2026); see the note for the reference.

Checked with Lean 4.37.1 and Mathlib v4.37.1.  To trust the result one only needs to read the
section "Definitions" and the statements of the four theorems named above; `indepDomNum_spec`,
`exists_maximum_critical` and `lemma4` confirm that the definitions behave as intended.

The proof and this formalization were written by Claude (Anthropic) at the request of Daoyi Wang.
-/

open Finset

namespace Wowii418c

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Definitions -/

/-- `N(S)`: the vertices adjacent to at least one vertex of `S`. -/
def nbr (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Finset V :=
  univ.filter fun v => ∃ u ∈ S, G.Adj u v

/-- `E(G[S])`: the edges of `G` with both ends in `S`. -/
def edgesIn (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S

/-- `i(G)`: the minimum size of an independent dominating set
(equivalently, of a maximal independent set; see `maximal_iff_dominating`). -/
noncomputable def indepDomNum (G : SimpleGraph V) : ℕ :=
  sInf {n | ∃ D : Finset V, G.IsIndepSet D ∧ (∀ v ∉ D, ∃ u ∈ D, G.Adj u v) ∧ D.card = n}

/-- `f(S) = |S| - |N(S)|`. -/
def f (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℤ :=
  (S.card : ℤ) - (nbr G S).card

/-- `C` is a critical independent set: it maximises `f` among the independent sets. -/
def IsCritical (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) : Prop :=
  G.IsIndepSet C ∧ ∀ U : Finset V, G.IsIndepSet U → f G U ≤ f G C

/-- The independence core: the intersection of all maximum independent sets. -/
noncomputable def core (G : SimpleGraph V) : Finset V :=
  open Classical in univ.filter fun v => ∀ M : Finset V, G.IsMaximumIndepSet M → v ∈ M

/-- `ker(G)`: the intersection of all critical independent sets. -/
noncomputable def ker (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  open Classical in univ.filter fun v => ∀ C : Finset V, IsCritical G C → v ∈ C

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-! ## Basic facts -/

@[simp] lemma mem_nbr {S : Finset V} {v : V} : v ∈ nbr G S ↔ ∃ u ∈ S, G.Adj u v := by
  simp [nbr]

lemma mem_core {v : V} : v ∈ core G ↔ ∀ M : Finset V, G.IsMaximumIndepSet M → v ∈ M := by
  simp [core]

lemma mem_ker {v : V} : v ∈ ker G ↔ ∀ C : Finset V, IsCritical G C → v ∈ C := by
  simp [ker]

lemma nbr_mono {S T : Finset V} (h : S ⊆ T) : nbr G S ⊆ nbr G T := by
  intro v; simp only [mem_nbr]; rintro ⟨u, hu, huv⟩; exact ⟨u, h hu, huv⟩

variable {G}

lemma indep_iff {S : Finset V} :
    G.IsIndepSet (S : Set V) ↔ ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v := by
  constructor
  · intro h u hu v hv huv
    exact h (mem_coe.2 hu) (mem_coe.2 hv) huv.ne huv
  · intro h u hu v hv _
    exact h u (mem_coe.1 hu) v (mem_coe.1 hv)

lemma indep_insert {S : Finset V} {v : V} (hS : G.IsIndepSet (S : Set V))
    (hv : ∀ u ∈ S, ¬ G.Adj u v) : G.IsIndepSet ((insert v S : Finset V) : Set V) := by
  have hS' := indep_iff.1 hS
  refine indep_iff.2 fun a ha b hb hab => ?_
  rcases mem_insert.1 ha with ha' | ha' <;> rcases mem_insert.1 hb with hb' | hb'
  · exact hab.ne (ha'.trans hb'.symm)
  · exact hv b hb' (ha' ▸ hab.symm)
  · exact hv a ha' (hb' ▸ hab)
  · exact hS' a ha' b hb' hab

/-- An independent set is maximal iff it is dominating, so `indepDomNum` is also the minimum
size of a maximal independent set. -/
lemma maximal_iff_dominating {D : Finset V} (hD : G.IsIndepSet (D : Set V)) :
    (∀ T : Finset V, G.IsIndepSet (T : Set V) → D ⊆ T → T = D) ↔
      ∀ v ∉ D, ∃ u ∈ D, G.Adj u v := by
  constructor
  · intro h v hv
    by_contra hcon
    push Not at hcon
    have : insert v D = D := h _ (indep_insert hD hcon) (subset_insert _ _)
    exact hv (this ▸ mem_insert_self v D)
  · intro h T hT hDT
    refine Subset.antisymm (fun v hv => ?_) hDT
    by_contra hvD
    obtain ⟨u, hu, huv⟩ := h v hvD
    exact indep_iff.1 hT u (hDT hu) v hv huv

/-- An independent `J ⊆ U` extends to a maximal independent set of `G[U]`. -/
lemma exists_extension {J U : Finset V} (hJ : G.IsIndepSet (J : Set V)) (hJU : J ⊆ U) :
    ∃ I : Finset V, J ⊆ I ∧ I ⊆ U ∧ G.IsIndepSet (I : Set V) ∧
      ∀ v ∈ U, v ∉ I → ∃ u ∈ I, G.Adj u v := by
  classical
  let F := U.powerset.filter fun I => J ⊆ I ∧ G.IsIndepSet (I : Set V)
  have hF : F.Nonempty := ⟨J, by simp [F, hJU, hJ]⟩
  obtain ⟨I, hI, hmax⟩ := exists_max_image F card hF
  simp only [F, mem_filter, mem_powerset] at hI hmax
  refine ⟨I, hI.2.1, hI.1, hI.2.2, fun v hvU hvI => ?_⟩
  by_contra hcon
  push Not at hcon
  have := hmax (insert v I) ⟨insert_subset hvU hI.1, hI.2.1.trans (subset_insert _ _),
    indep_insert hI.2.2 hcon⟩
  rw [card_insert_of_notMem hvI] at this
  omega

/-! ## Sanity checks on the definitions -/

/-- `indepDomNum G` is the minimum size of a maximal independent set: it is attained by one,
and it is a lower bound for all of them. -/
theorem indepDomNum_spec :
    (∃ D : Finset V, Maximal G.IsIndepSet (D : Set V) ∧ D.card = indepDomNum G) ∧
      ∀ D : Finset V, Maximal G.IsIndepSet (D : Set V) → indepDomNum G ≤ D.card := by
  classical
  have key : ∀ D : Finset V, Maximal G.IsIndepSet (D : Set V) ↔
      G.IsIndepSet (D : Set V) ∧ ∀ v ∉ D, ∃ u ∈ D, G.Adj u v := by
    intro D
    rw [SimpleGraph.isMaximalIndepSet_iff]
    refine and_congr_right fun hD => ?_
    rw [← maximal_iff_dominating hD]
    constructor
    · intro h T hT hDT
      exact Subset.antisymm (coe_subset.1 (h T hT (coe_subset.2 hDT))) hDT
    · intro h T hT hDT
      have hT' : ((T.toFinset : Finset V) : Set V) = T := Set.coe_toFinset T
      have := h T.toFinset (hT'.symm ▸ hT) (coe_subset.1 (hT'.symm ▸ hDT))
      rw [← hT', this]
  constructor
  · obtain ⟨I, -, -, hI, hmax⟩ :=
      exists_extension (G := G) (J := ∅) (U := univ) (by simp) (empty_subset _)
    obtain ⟨D, hD, hdom, hc⟩ := Nat.sInf_mem
      (s := {n | ∃ D : Finset V, G.IsIndepSet D ∧ (∀ v ∉ D, ∃ u ∈ D, G.Adj u v) ∧ D.card = n})
      ⟨_, I, hI, fun v hv => hmax v (mem_univ v) hv, rfl⟩
    exact ⟨D, (key D).2 ⟨hD, hdom⟩, hc⟩
  · intro D hD
    exact Nat.sInf_le ⟨D, ((key D).1 hD).1, ((key D).1 hD).2, rfl⟩

/-- There is a maximum critical independent set. -/
theorem exists_maximum_critical :
    ∃ C : Finset V, IsCritical G C ∧ ∀ C' : Finset V, IsCritical G C' → C'.card ≤ C.card := by
  classical
  obtain ⟨C, hC, hmax⟩ := exists_max_image
    (univ.filter fun U : Finset V => G.IsIndepSet (U : Set V)) (f G) ⟨∅, by simp⟩
  simp only [mem_filter, mem_univ, true_and] at hC hmax
  obtain ⟨M, hM, hM'⟩ := exists_max_image
    (univ.filter fun U : Finset V => IsCritical G U) card ⟨C, by simpa using ⟨hC, hmax⟩⟩
  simp only [mem_filter, mem_univ, true_and] at hM hM'
  exact ⟨M, hM, hM'⟩

/-! ## Lemmas 3 and 4 -/

/-- Lemma 3 of the note. -/
theorem lemma3 {X : Finset V} (hX : G.IsIndepSet (X : Set V)) :
    ∃ X₀ ⊆ X, f G X ≤ f G X₀ ∧
      (∀ M : Finset V, G.IsMaximumIndepSet M → X₀ ⊆ M) ∧
      (∀ C : Finset V, IsCritical G C → X₀ ⊆ C) := by
  classical
  -- `X₀` maximises `f` on subsets of `X`, and is minimal under inclusion with this property
  obtain ⟨Z, hZ, hZmax⟩ := exists_max_image X.powerset (f G) ⟨X, by simp⟩
  let F := X.powerset.filter fun Y => f G Y = f G Z
  obtain ⟨X₀, hX₀F, hmin⟩ := exists_min_image F card ⟨Z, by simpa [F] using hZ⟩
  simp only [F, mem_filter, mem_powerset] at hX₀F hmin hZmax
  obtain ⟨hX₀X, hfX₀⟩ := hX₀F
  -- inequality (1)
  have h1 : ∀ Y ⊆ X₀, Y ≠ X₀ → f G Y < f G X₀ := by
    intro Y hY hne
    refine lt_of_le_of_ne (hfX₀ ▸ hZmax Y (hY.trans hX₀X)) fun heq => ?_
    have hle := hmin Y ⟨hY.trans hX₀X, heq.trans hfX₀⟩
    exact hne (eq_of_subset_of_card_le hY hle)
  have hind := indep_iff.1 hX
  have hind₀ : ∀ u ∈ X₀, ∀ v ∈ X₀, ¬ G.Adj u v :=
    fun u hu v hv => hind u (hX₀X hu) v (hX₀X hv)
  refine ⟨X₀, hX₀X, ?_, ?_, ?_⟩
  · -- (a)
    exact hfX₀ ▸ hZmax X Subset.rfl
  · -- (b)
    intro M hM
    by_contra hsub
    have hMi := indep_iff.1 hM.isIndepSet
    let Y := X₀ ∩ M
    have hY : Y ≠ X₀ := fun h => hsub (inter_eq_left.1 h)
    have hlt := h1 Y inter_subset_left hY
    let M' := (M \ nbr G X₀) ∪ X₀
    have hM' : G.IsIndepSet (M' : Set V) := by
      refine indep_iff.2 ?_
      intro a ha b hb hab
      simp only [M', mem_union, mem_sdiff, mem_nbr, not_exists, not_and] at ha hb
      rcases ha with ⟨ha, ha'⟩ | ha <;> rcases hb with ⟨hb, hb'⟩ | hb
      · exact hMi a ha b hb hab
      · exact ha' b hb hab.symm
      · exact hb' a ha hab
      · exact hind₀ a ha b hb hab
    have hle := hM.maximum M' hM'
    -- `M ∩ N(X₀) ⊆ N(X₀) ∖ N(Y)`
    have hs : M ∩ nbr G X₀ ⊆ nbr G X₀ \ nbr G Y := by
      intro v hv
      simp only [mem_inter, mem_sdiff, Y] at hv ⊢
      refine ⟨hv.2, fun h => ?_⟩
      obtain ⟨u, hu, huv⟩ := (mem_nbr G).1 h
      exact hMi u (mem_inter.1 hu).2 v hv.1 huv
    have c1 := card_le_card hs
    have c2 := card_sdiff_add_card_eq_card (nbr_mono G (inter_subset_left : Y ⊆ X₀))
    -- `|M'| = |M ∖ N(X₀)| + |X₀ ∖ (M ∖ N(X₀))|` and `X₀ ∩ N(X₀) = ∅`
    have hX₀N : ∀ v ∈ X₀, v ∉ nbr G X₀ := by
      intro v hv h
      obtain ⟨u, hu, huv⟩ := (mem_nbr G).1 h
      exact hind₀ u hu v hv huv
    have e1 : (M \ nbr G X₀) ∩ X₀ = Y := by
      ext v
      simp only [mem_inter, mem_sdiff, Y]
      constructor
      · rintro ⟨⟨h, _⟩, h'⟩; exact ⟨h', h⟩
      · rintro ⟨h', h⟩; exact ⟨⟨h, hX₀N v h'⟩, h'⟩
    have c3 := card_union_add_card_inter (M \ nbr G X₀) X₀
    rw [e1] at c3
    have c4 := card_sdiff_add_card_inter M (nbr G X₀)
    have c5 : #M' = #(M \ nbr G X₀ ∪ X₀) := rfl
    have c6 : #(nbr G Y) = #(nbr G (X₀ ∩ M)) := rfl
    have c7 : #(nbr G X₀ \ nbr G Y) = #(nbr G X₀ \ nbr G (X₀ ∩ M)) := rfl
    have c8 : #(X₀ \ M) + #Y = #X₀ := card_sdiff_add_card_inter X₀ M
    unfold f at hlt
    omega
  · -- (c)
    intro C hC
    by_contra hsub
    let Y := X₀ ∩ C
    have hY : Y ≠ X₀ := fun h => hsub (inter_eq_left.1 h)
    have hlt := h1 Y inter_subset_left hY
    let S := X₀ ∪ C
    have hNS : nbr G S = nbr G X₀ ∪ nbr G C := by
      ext v
      simp only [S, mem_nbr, mem_union]
      constructor
      · rintro ⟨u, hu | hu, h⟩
        exacts [Or.inl ⟨u, hu, h⟩, Or.inr ⟨u, hu, h⟩]
      · rintro (⟨u, hu, h⟩ | ⟨u, hu, h⟩)
        exacts [⟨u, Or.inl hu, h⟩, ⟨u, Or.inr hu, h⟩]
    have hNY : nbr G Y ⊆ nbr G X₀ ∩ nbr G C :=
      subset_inter (nbr_mono G inter_subset_left) (nbr_mono G inter_subset_right)
    have c1 := card_union_add_card_inter X₀ C
    have c2 := card_union_add_card_inter (nbr G X₀) (nbr G C)
    have c3 := card_le_card hNY
    let T := S \ nbr G S
    have hT : G.IsIndepSet (T : Set V) := by
      refine indep_iff.2 ?_
      intro a ha b hb hab
      exact (mem_sdiff.1 hb).2 ((mem_nbr G).2 ⟨a, (mem_sdiff.1 ha).1, hab⟩)
    have hNT : nbr G T ⊆ nbr G S \ S := by
      intro v hv
      obtain ⟨u, hu, huv⟩ := (mem_nbr G).1 hv
      refine mem_sdiff.2 ⟨(mem_nbr G).2 ⟨u, (mem_sdiff.1 hu).1, huv⟩, fun hvS => ?_⟩
      exact (mem_sdiff.1 hu).2 ((mem_nbr G).2 ⟨v, hvS, huv.symm⟩)
    have c4 := card_le_card hNT
    have c5 := card_sdiff_add_card_inter S (nbr G S)
    have c6 := card_sdiff_add_card_inter (nbr G S) S
    rw [inter_comm] at c6
    have hle := hC.2 T hT
    have c7 : #(nbr G S) = #(nbr G X₀ ∪ nbr G C) := by rw [hNS]
    have c8 : #S = #(X₀ ∪ C) := rfl
    have c9 : #T = #(S \ nbr G S) := rfl
    have c10 : #Y = #(X₀ ∩ C) := rfl
    unfold f at hlt hle
    omega

/-- Lemma 4 of the note (Levit and Mandrescu): `ker(G)` is itself a critical independent set, and
it is contained in the independence core. -/
theorem lemma4 : IsCritical G (ker G) ∧ ker G ⊆ core G := by
  obtain ⟨C, hC, -⟩ := exists_maximum_critical (G := G)
  obtain ⟨X₀, hX₀, ha, hb, hc⟩ := lemma3 hC.1
  have hi : G.IsIndepSet (X₀ : Set V) :=
    indep_iff.2 fun u hu v hv => indep_iff.1 hC.1 u (hX₀ hu) v (hX₀ hv)
  have hcrit : IsCritical G X₀ := ⟨hi, fun U hU => (hC.2 U hU).trans ha⟩
  have hker : ker G = X₀ :=
    Subset.antisymm (fun v hv => (mem_ker G).1 hv X₀ hcrit)
      fun v hv => (mem_ker G).2 fun C' hC' => hc C' hC' hv
  rw [hker]
  exact ⟨hcrit, fun v hv => (mem_core G).2 fun M hM => hb M hM hv⟩

/-! ## Theorem 1 -/

lemma card_le_indepNum_induce {I A : Finset V} (hI : G.IsIndepSet (I : Set V))
    (hIA : Disjoint I A) : I.card ≤ (G.induce ((A : Set V)ᶜ)).indepNum := by
  classical
  let I' : Finset ((A : Set V)ᶜ : Set V) := I.subtype (· ∈ (A : Set V)ᶜ)
  have hc : I'.card = I.card := by
    rw [card_subtype, filter_true_of_mem]
    intro v hv
    simpa using disjoint_left.1 hIA hv
  rw [← hc]
  refine SimpleGraph.IsIndepSet.card_le_indepNum ?_
  intro a ha b hb _ hab
  simp only [I', mem_coe, mem_subtype] at ha hb
  exact indep_iff.1 hI _ ha _ hb hab

/-- **Theorem 1** of the note.  For every finite graph `G` and every set `A` of vertices,
`i(G) ≤ α(G[V ∖ A]) + |E(G[N(A)])| + |A ∩ ker(G)|`. -/
theorem theorem1 (A : Finset V) :
    indepDomNum G ≤
      (G.induce ((A : Set V)ᶜ)).indepNum + (edgesIn G (nbr G A)).card + (A ∩ ker G).card := by
  classical
  -- Step 1
  let Q := nbr G A \ A
  obtain ⟨J, -, hJQ, hJ, hJmax⟩ :=
    exists_extension (G := G) (J := ∅) (U := Q) (by simp) (empty_subset _)
  have hQA : Q ⊆ Aᶜ := fun v hv => mem_compl.2 (mem_sdiff.1 hv).2
  obtain ⟨I, hJI, hIA, hI, hImax⟩ := exists_extension hJ (hJQ.trans hQA)
  obtain ⟨D, hID, -, hD, hDmax⟩ := exists_extension hI (subset_univ I)
  have hDi := indep_iff.1 hD
  have hDA : D \ A = I := by
    refine Subset.antisymm (fun v hv => ?_) fun v hv =>
      mem_sdiff.2 ⟨hID hv, mem_compl.1 (hIA hv)⟩
    by_contra hvI
    obtain ⟨u, hu, huv⟩ := hImax v (mem_compl.2 (mem_sdiff.1 hv).2) hvI
    exact hDi u (hID hu) v (mem_sdiff.1 hv).1 huv
  have s1 : indepDomNum G ≤ D.card :=
    Nat.sInf_le ⟨D, hD, fun v hv => hDmax v (mem_univ v) hv, rfl⟩
  have s1' : I.card ≤ (G.induce ((A : Set V)ᶜ)).indepNum :=
    card_le_indepNum_induce hI (disjoint_left.2 fun v hv => mem_compl.1 (hIA hv))
  have s1'' := card_sdiff_add_card_inter D A
  rw [hDA] at s1''
  let A₁ := (D ∩ A).filter fun u => ∃ v ∈ A, G.Adj u v
  let A₂ := (D ∩ A).filter fun u => ¬ ∃ v ∈ A, G.Adj u v
  let W := Q \ J
  have s12 : A₁.card + A₂.card = (D ∩ A).card :=
    card_filter_add_card_filter_not (s := D ∩ A) (fun u => ∃ v ∈ A, G.Adj u v)
  -- Step 2
  have s2 : nbr G A₂ ⊆ W := by
    intro v hv
    obtain ⟨u, hu, huv⟩ := (mem_nbr G).1 hv
    obtain ⟨huDA, hu'⟩ := mem_filter.1 hu
    obtain ⟨huD, huA⟩ := mem_inter.1 huDA
    refine mem_sdiff.2 ⟨mem_sdiff.2 ⟨(mem_nbr G).2 ⟨u, huA, huv⟩, fun hvA => hu' ⟨v, hvA, huv⟩⟩,
      fun hvJ => hDi u huD v (hID (hJI hvJ)) huv⟩
  -- Step 3
  have s3 : A₁.card + W.card ≤ (edgesIn G (nbr G A)).card := by
    have hA₁ : ∀ u ∈ A₁, u ∈ D ∧ u ∈ A ∧ ∃ v ∈ A, G.Adj u v := by
      intro u hu
      obtain ⟨h, h'⟩ := mem_filter.1 hu
      exact ⟨(mem_inter.1 h).1, (mem_inter.1 h).2, h'⟩
    have hW : ∀ w ∈ W, w ∈ nbr G A ∧ w ∉ A ∧ w ∉ J ∧ ∃ j ∈ J, G.Adj w j := by
      intro w hw
      obtain ⟨hwQ, hwJ⟩ := mem_sdiff.1 hw
      obtain ⟨j, hj, hjw⟩ := hJmax w hwQ hwJ
      exact ⟨(mem_sdiff.1 hwQ).1, (mem_sdiff.1 hwQ).2, hwJ, j, hj, hjw.symm⟩
    have hdis : Disjoint A₁ W :=
      disjoint_left.2 fun v h h' => (hW v h').2.1 (hA₁ v h).2.1
    rw [← card_union_of_disjoint hdis]
    -- choose the other end of the edge
    have hg : ∀ x, ∃ y, (x ∈ A₁ → y ∈ A ∧ G.Adj x y) ∧ (x ∈ W → y ∈ J ∧ G.Adj x y) := by
      intro x
      by_cases h : x ∈ A₁
      · obtain ⟨y, hy, hxy⟩ := (hA₁ x h).2.2
        exact ⟨y, fun _ => ⟨hy, hxy⟩, fun h' => absurd h' (disjoint_left.1 hdis h)⟩
      · by_cases h' : x ∈ W
        · obtain ⟨y, hy, hxy⟩ := (hW x h').2.2.2
          exact ⟨y, fun h'' => absurd h'' h, fun _ => ⟨hy, hxy⟩⟩
        · exact ⟨x, fun h'' => absurd h'' h, fun h'' => absurd h'' h'⟩
    choose g hgA hgW using hg
    have hJ' : ∀ j ∈ J, j ∈ nbr G A ∧ j ∉ A := fun j hj => mem_sdiff.1 (hJQ hj)
    refine card_le_card_of_injOn (fun x => s(x, g x)) ?_ ?_
    · intro x hx
      rcases mem_union.1 (mem_coe.1 hx) with h | h
      · obtain ⟨hy, hxy⟩ := hgA x h
        have hxA := (hA₁ x h).2.1
        simp only [edgesIn, coe_filter, Set.mem_ofPred_eq, SimpleGraph.mem_edgeFinset,
          SimpleGraph.mem_edgeSet, Sym2.mem_iff, forall_eq_or_imp, forall_eq, mem_nbr]
        exact ⟨hxy, ⟨g x, hy, hxy.symm⟩, ⟨x, hxA, hxy⟩⟩
      · obtain ⟨hy, hxy⟩ := hgW x h
        simp only [edgesIn, coe_filter, Set.mem_ofPred_eq, SimpleGraph.mem_edgeFinset,
          SimpleGraph.mem_edgeSet, Sym2.mem_iff, forall_eq_or_imp, forall_eq]
        exact ⟨hxy, (hW x h).1, (hJ' _ hy).1⟩
    · intro x hx y hy hxy
      rcases Sym2.eq_iff.1 hxy with ⟨h, -⟩ | ⟨h, h'⟩
      · exact h
      · exfalso
        rcases mem_union.1 (mem_coe.1 hx) with hx | hx <;>
          rcases mem_union.1 (mem_coe.1 hy) with hy | hy
        · exact hDi x (hA₁ x hx).1 y (hA₁ y hy).1 (h' ▸ (hgA x hx).2)
        · exact (hJ' _ (hgW y hy).1).2 (h ▸ (hA₁ x hx).2.1)
        · exact (hW x hx).2.1 (h ▸ (hgA y hy).1)
        · exact (hW x hx).2.2.1 (h ▸ (hgW y hy).1)
  -- Step 4
  have hA₂D : A₂ ⊆ D := fun v hv => (mem_inter.1 (mem_filter.1 hv).1).1
  have hA₂A : A₂ ⊆ A := fun v hv => (mem_inter.1 (mem_filter.1 hv).1).2
  have hA₂ : G.IsIndepSet (A₂ : Set V) :=
    indep_iff.2 fun u hu v hv => hDi u (hA₂D hu) v (hA₂D hv)
  obtain ⟨X₀, hX₀, ha, -, hc⟩ := lemma3 hA₂
  have hX₀k : X₀ ⊆ ker G := fun v hv => (mem_ker G).2 fun C hC => hc C hC hv
  have c1 := card_le_card (subset_inter (hX₀.trans hA₂A) hX₀k)
  have c2 := card_le_card s2
  unfold f at ha
  omega

/-- **Corollary 2** of the note: the same bound for both readings of `I_c`.  Here `Ic` is a critical
independent set of `G` or the intersection of all maximum independent sets of `G`. -/
theorem corollary2 (A Ic : Finset V) (hIc : IsCritical G Ic ∨ Ic = core G) :
    indepDomNum G ≤
      (G.induce ((A : Set V)ᶜ)).indepNum + (edgesIn G (nbr G A)).card + (A ∩ Ic).card := by
  have hk : ker G ⊆ Ic := by
    rcases hIc with h | rfl
    · exact fun v hv => (mem_ker G).1 hv Ic h
    · exact lemma4.2
  have h1 := theorem1 (G := G) A
  have h2 := card_le_card (inter_subset_inter_left hk : A ∩ ker G ⊆ A ∩ Ic)
  omega

/-! ## The conjecture as listed -/

/-- Conjecture 418c, with `I_c` a critical independent set.  (Taking `Ic` of maximum size among
the critical independent sets gives the reading "maximum critical independent set".) -/
theorem conjecture418c_critical (_hconn : G.Connected) (_hn : 3 < Fintype.card V)
    (Ic : Finset V) (hIc : IsCritical G Ic) :
    let A := univ.filter fun v => G.degree v = G.minDegree
    indepDomNum G ≤
      (G.induce ((A : Set V)ᶜ)).indepNum + (edgesIn G (nbr G A)).card + (A ∩ Ic).card :=
  corollary2 _ Ic (Or.inl hIc)

/-- Conjecture 418c, with `I_c` the intersection of all maximum independent sets. -/
theorem conjecture418c_core (_hconn : G.Connected) (_hn : 3 < Fintype.card V) :
    let A := univ.filter fun v => G.degree v = G.minDegree
    indepDomNum G ≤
      (G.induce ((A : Set V)ᶜ)).indepNum + (edgesIn G (nbr G A)).card + (A ∩ core G).card :=
  corollary2 _ _ (Or.inr rfl)

end Wowii418c

#print axioms Wowii418c.theorem1
#print axioms Wowii418c.corollary2
#print axioms Wowii418c.conjecture418c_critical
#print axioms Wowii418c.conjecture418c_core
#print axioms Wowii418c.lemma4
