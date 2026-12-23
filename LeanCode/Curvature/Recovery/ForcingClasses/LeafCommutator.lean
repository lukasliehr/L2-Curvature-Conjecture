import Curvature.Connection.Equations.BoxLaplacianSetting
import Curvature.Connection.Equations.ElectricPotential
import Curvature.Recovery.ForcingClasses.Tables

/-!
# The differentiated leaf commutator

Lemma `st:fd178-1:leaf`. The commutator `[□,Δ]f` of an entry `f` of the triple is a list over the
generators (Q) and (T) of the order one, with a number of terms and coefficients that are chosen
before the setting. The row `k_ij d_i d_j Tf` is contracted because `k_ij = -(A_i)^0_j`. The row
with the electric part `E` consists of the skew forms `Q_ap(d_b f,U_apb)`, where the electric
potential `U` is a list over the entries of the spatial connection, and of products of three
factors. All other terms are generators (T). A word of length `m-1` keeps the lists.
-/

open Set
open scoped ContDiff Manifold Topology Pointwise
noncomputable section

namespace Curvature.Recovery.ForcingClasses

open Connection (BoxIndex D Mat Setting boxFamily operatorComm)
open Connection.Family
open Generators
open LapseWords (dW)

universe u v w

/-- Sums of lists, written pointwise. -/
theorem lists_sum {M : Type*} {S : Set (M → ℝ)} {N n : ℕ} {b : ℝ} {x : Fin n → M → ℝ}
    (h : ∀ i, x i ∈ lists S N b) : (fun p => ∑ i, x i p) ∈ lists S (n * N) b := by
  have h' := Listed.sum_fin h
  rwa [show ∑ i, x i = fun p => ∑ i, x i p from funext fun p => Finset.sum_apply p _ x] at h'

/-- Combinations of members, written pointwise. -/
theorem lists_combination {M ι : Type*} [Fintype ι] {S : Set (M → ℝ)} {b : ℝ} (c : ι → ℝ)
    {x : ι → M → ℝ} (hc : ∀ i, |c i| ≤ b) (hx : ∀ i, x i ∈ S) :
    (fun p => ∑ i, c i * x i p) ∈ lists S (Fintype.card ι) b := by
  have h := Listed.of_fintype c x le_rfl hc hx
  rwa [show ∑ i, c i • x i = fun p => ∑ i, c i * x i p from
    funext fun p => Finset.sum_apply p _ fun i => c i • x i] at h

/-- A divergence with a skew potential is a sum of skew forms. -/
theorem skew_sum {n : ℕ} (x : Fin n → ℝ) (y : Fin n → Fin n → Fin n → ℝ)
    (hy : ∀ a p q, y a p q = -y p a q) :
    ∑ a, (∑ p, y a p p) * x a = 1/2 * ∑ a, ∑ p, (x a * y a p p - x p * y a p a) := by
  have h : ∑ a, ∑ p, x p * y a p a = -∑ a, ∑ p, x a * y a p p := by
    rw [Finset.sum_comm,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun p _ => by rw [hy p a p,mul_neg]
  have h' : ∑ a, (∑ p, y a p p) * x a = ∑ a, ∑ p, x a * y a p p :=
    Finset.sum_congr rfl fun a _ => by rw [mul_comm,Finset.mul_sum]
  simp only [Finset.sum_sub_distrib]
  rw [h,h']
  ring

section Rows

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  {C : Setting I g t} {B : Fin 3 → M → Mat} {N : ℕ} {b K : ℝ} {f : M → ℝ}

theorem accel_mem (i : Fin 3) : C.a i ∈ C.family accel := by
  rw [C.family_accel]
  exact ⟨i,rfl⟩

theorem product_term (h : f ∈ productTerms C B 1) :
    f ∈ lists (contractions C B 1 ∪ productTerms C B 1) 1 1 := Listed.of_mem (.inr h)

/-- The row `k_ij d_i d_j Tf` is a sum of three contracted products. -/
theorem boost_row (hf : f ∈ triple B) :
    (fun z => ∑ i, ∑ j, C.k i j z * C.d (fun y => C.d (C.T f) y j) z i) ∈
      lists (contractions C B 1 ∪ productTerms C B 1) 3 1 := by
  have h (j : Fin 3) : (fun z => ∑ i, spatialEntry C 0 j.succ i z *
      C.d (fun y => C.d (C.T f) y j) z i) ∈
        lists (contractions C B 1 ∪ productTerms C B 1) 1 1 :=
    Listed.of_mem (.inl (.inl ⟨[],[j],0,j.succ,rfl,C.T f,.inr (mem_image_of_mem _ hf),rfl⟩))
  refine (congrArg (· ∈ lists _ 3 1) (funext fun z => ?_)).mpr (Listed.neg (lists_sum h))
  change _ = -∑ j : Fin 3, ∑ i : Fin 3, spatialEntry C 0 j.succ i z * _
  rw [Finset.sum_comm,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [spatialEntry,(C.boost_entries z i j).1]
  ring

/-! ### The electric part -/

/-- A skew form of `d_l f` with a list over the entries of the spatial connection. -/
theorem skew_list (hf : f ∈ triple B) (l i j : Fin 3) {u : M → ℝ}
    (hu : u ∈ lists (C.family space) N b) :
    (fun z => C.d (fun y => C.d f y l) z i * C.d u z j -
      C.d (fun y => C.d f y l) z j * C.d u z i) ∈
        lists (contractions C B 1 ∪ productTerms C B 1) N b := by
  refine Listed.image (φ := fun u : M → ℝ => fun z => C.d (fun y => C.d f y l) z i * C.d u z j -
      C.d (fun y => C.d f y l) z j * C.d u z i) (fun q c u hu => ?_) hu fun u hu =>
    .inl (.inr ⟨[],[],i,j,rfl,_,.inr ⟨l,f,hf,rfl⟩,u,hu,rfl⟩)
  funext z
  have he (n : Fin 3) : C.d (∑ h, c h • u h) z n = ∑ h, c h * C.d (u h) z n := by
    refine (congrFun (action_sum (X := C.e n.succ) c fun h =>
      (C.isFamily space).smooth _ (hu h)) z).trans ?_
    rw [Finset.sum_apply]
    rfl
  rw [Finset.sum_apply]
  change _ * C.d (∑ h, c h • u h) z j - _ * C.d (∑ h, c h • u h) z i = ∑ h, c h * (_ - _)
  rw [he,he,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun h _ => by ring

/-- The electric potential `U_apb = (A_b)^p_a + δ_pb β_a - δ_ab β_p` is a list over the entries of
the spatial connection. -/
theorem electricU_list (a p b : Fin 3) : C.electricU a p b ∈ lists (C.family space) 7 1 := by
  have hr (i : Fin 3) (α β : Fin 4) : spatialEntry C α β i ∈ lists (C.family space) 1 1 :=
    Listed.of_mem (spatialEntry_mem C α β i)
  have hb (l : Fin 3) : C.beta l ∈ lists (C.family space) 3 1 :=
    lists_sum fun i => hr i l.succ i.succ
  have hi (q : Prop) [Decidable q] (l : Fin 3) :
      (fun z => if q then C.beta l z else 0) ∈ lists (C.family space) 3 1 := by
    split_ifs
    · exact hb l
    · exact lists_zero _ _ _
  exact Listed.sub (Listed.add (hr b p.succ a.succ) (hi (p = b) a)) (hi (a = b) p)

/-- The products of two entries of the spatial connection with a second derivative. -/
theorem square_second (hf : f ∈ triple B) (h : (space * space).Index) (i j : Fin 3) :
    (fun z => C.value (space * space) h z * C.d (fun y => C.d f y j) z i) ∈
      contractions C B 1 ∪ productTerms C B 1 := by
  have hh : C.value (space * space) h ∈ C.family (space * space) := mem_range_self h
  rw [C.family_prod] at hh
  obtain ⟨u,hu,v,hv,he⟩ := hh
  rw [← he]
  exact .inr (triple_mem (X := [(.A,0)]) (Y := [(.A,0)]) (Z := [(.B,2)]) (by decide)
    (.one (jet_zero hu)) (.one (jet_zero hv)) (.one ⟨[i,j],rfl,f,hf,rfl⟩))

/-- The row `E_ij d_i d_j f` with the coefficients of the potential and of the quadratic form. -/
theorem electric_row {c : Fin 3 → Fin 3 → (space * space).Index → ℝ} {n : ℕ}
    (hn : Fintype.card (space * space).Index ≤ n) (hc : ∀ a b h, |c a b h| ≤ K) (hK : 1 ≤ K)
    (hU : ∀ a p b z, C.electricU a p b z = -C.electricU p a b z)
    (hD : ∀ a b z, C.electricD a b z = ∑ h, c a b h * C.value (space * space) h z)
    (hE : ∀ a b z, C.electric a b z = ∑ p, C.d (C.electricU a p b) z p + C.electricD a b z)
    (hf : f ∈ triple B) :
    (fun z => ∑ i, ∑ j, C.electric i j z * C.d (fun y => C.d f y j) z i) ∈
      lists (contractions C B 1 ∪ productTerms C B 1) (3 * (3 * (3 * 7)) + 3 * (3 * n)) K := by
  have h₁ : (fun z => ∑ j : Fin 3, ∑ a : Fin 3, ∑ p : Fin 3,
      (C.d (fun y => C.d f y j) z a * C.d (C.electricU a p j) z p -
        C.d (fun y => C.d f y j) z p * C.d (C.electricU a p j) z a)) ∈
          lists (contractions C B 1 ∪ productTerms C B 1) (3 * (3 * (3 * 7))) 1 :=
    lists_sum fun j => lists_sum fun a => lists_sum fun p => skew_list hf j a p
      (electricU_list a p j)
  have h₂ (i j : Fin 3) : (fun z => ∑ h, c i j h * (C.value (space * space) h z *
      C.d (fun y => C.d f y j) z i)) ∈ lists (contractions C B 1 ∪ productTerms C B 1) n K :=
    lists_mono subset_rfl hn le_rfl
      (lists_combination (c i j) (hc i j) fun h => square_second hf h i j)
  have h₃ : (fun z => ∑ i : Fin 3, ∑ j : Fin 3, ∑ h, c i j h * (C.value (space * space) h z *
      C.d (fun y => C.d f y j) z i)) ∈ lists (contractions C B 1 ∪ productTerms C B 1)
        (3 * (3 * n)) K := lists_sum fun i => lists_sum (h₂ i)
  have h₄ : |(1/2:ℝ)| * 1 ≤ K := by
    rw [abs_of_pos (by norm_num)]
    linarith
  have hy (z : M) (j a p q : Fin 3) :
      C.d (C.electricU a p j) z q = -C.d (C.electricU p a j) z q := by
    rw [show C.electricU a p j = -C.electricU p a j from funext fun z => hU a p j z]
    exact congrFun (C.d_neg (C.electricU p a j) q) z
  have he (z : M) : ∑ i, ∑ j, C.electric i j z * C.d (fun y => C.d f y j) z i =
      1/2 * (∑ j : Fin 3, ∑ a : Fin 3, ∑ p : Fin 3,
        (C.d (fun y => C.d f y j) z a * C.d (C.electricU a p j) z p -
          C.d (fun y => C.d f y j) z p * C.d (C.electricU a p j) z a)) +
        ∑ i : Fin 3, ∑ j : Fin 3, ∑ h, c i j h * (C.value (space * space) h z *
          C.d (fun y => C.d f y j) z i) := by
    simp only [hE,add_mul,Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => ?_)
    · rw [Finset.sum_comm,Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => skew_sum (fun a => C.d (fun y => C.d f y j) z a)
        (fun a p q => C.d (C.electricU a p j) z q) (hy z j)
    · rw [hD,Finset.sum_mul]
      exact Finset.sum_congr rfl fun h _ => mul_assoc _ _ _
  rw [funext he]
  exact Listed.add (Listed.smul h₁ (1/2) h₄) h₃

/-! ### The other products -/

/-- The products `a_i d_i T²f`. -/
theorem accel_row (hf : f ∈ triple B) : (fun z => ∑ i, C.a i z * C.d (C.T (C.T f)) z i) ∈
    lists (contractions C B 1 ∪ productTerms C B 1) 3 1 :=
  lists_sum fun i => product_term (accel_second (r := 0) (s := 1) rfl (jet_zero (accel_mem i))
    ⟨[i],rfl,_,mem_image_of_mem _ (mem_image_of_mem _ hf),rfl⟩)

/-- The products `(|k|² + |a|²) T²f`. -/
theorem square_row (hf : f ∈ triple B) :
    (fun z => (C.normSqK z + C.normSqA z) * C.T (C.T f) z) ∈
      lists (contractions C B 1 ∪ productTerms C B 1) 12 1 := by
  have hT : Typed C B [(.TTB,0)] (C.T (C.T f)) :=
    .one (jet_zero (mem_image_of_mem _ (mem_image_of_mem _ hf)))
  have hk (i j : Fin 3) : Typed C B [(.A,0)] (spatialEntry C 0 j.succ i) :=
    .one (jet_zero (spatialEntry_mem C 0 j.succ i))
  have h₁ := lists_sum fun i => lists_sum fun j =>
    product_term (triple_mem (by decide) (hk i j) (hk i j) hT)
  have ha (i : Fin 3) : Typed C B [(.A₀,0)] (C.a i) :=
    .one (jet_zero (accel_subset_time C (accel_mem i)))
  have h₂ := lists_sum fun i => product_term (triple_mem (by decide) (ha i) (ha i) hT)
  refine (congrArg (· ∈ lists _ 12 1) (funext fun z => ?_)).mpr (Listed.add h₁ h₂)
  change _ = ∑ i : Fin 3, ∑ j : Fin 3, spatialEntry C 0 j.succ i z * spatialEntry C 0 j.succ i z *
    C.T (C.T f) z + ∑ i : Fin 3, C.a i z * C.a i z * C.T (C.T f) z
  rw [Setting.normSqK,Setting.normSqA,add_mul,Finset.sum_mul,Finset.sum_mul]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_)
    (Finset.sum_congr rfl fun i _ => by rw [sq])
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [spatialEntry,(C.boost_entries z i j).1]
  ring

/-- The products `(Ta_i) d_i Tf`. -/
theorem rate_row (hf : f ∈ triple B) : (fun z => ∑ i, C.T (C.a i) z * C.d (C.T f) z i) ∈
    lists (contractions C B 1 ∪ productTerms C B 1) 3 1 := by
  refine (congrArg (· ∈ lists _ 3 1) (funext fun z => Finset.sum_congr rfl fun i _ =>
    mul_comm _ _)).mpr (lists_sum fun i => product_term (first_time (r := 1) (s := 0) rfl
      ⟨[i],rfl,_,.inr (mem_image_of_mem _ hf),rfl⟩
      (jet_zero (T_accel_subset C (mem_image_of_mem _ (accel_mem i))))))

/-- The derivatives and the values of the entries of `(A,A₀)` in the factor `d𝒜, TA, Ta`. -/
theorem typed_rate (hf : f ∈ C.family (conn.d + space.T + accel.T)) :
    Typed C B [(.A,1),(.A₀,1),(.TA,0),(.TA₀,0)] f := by
  rw [C.family_union,C.family_union,C.family_d,C.family_T,C.family_T,C.family_union] at hf
  rcases hf with (⟨i,u,hu | hu,rfl⟩ | hf) | hf
  · exact ⟨(.A,1),by simp,[i],rfl,u,hu,rfl⟩
  · exact ⟨(.A₀,1),by simp,[i],rfl,u,hu,rfl⟩
  · exact ⟨(.TA,0),by simp,jet_zero hf⟩
  · exact ⟨(.TA₀,0),by simp,jet_zero (T_accel_subset C hf)⟩

/-- Every product of the remainder of the commutator is a generator (T) of the order one. -/
theorem boxTerm_mem (hf : f ∈ triple B) (h : BoxIndex) :
    (fun z => C.boxTerm f z h) ∈ productTerms C B 1 := by
  rcases h with ⟨h,x⟩ | ⟨h,x⟩
  · have hh : C.value (conn * conn) h ∈ C.family (conn * conn) := mem_range_self h
    rw [C.family_prod] at hh
    obtain ⟨u,hu,v,hv,he⟩ := hh
    have hx : Typed C B [(.B,2),(.TB,1)] fun z => C.secondWord f z x := by
      rcases x with ⟨i,j⟩ | i
      · exact ⟨(.B,2),by simp,[i,j],rfl,f,hf,rfl⟩
      · exact ⟨(.TB,1),by simp,[i],rfl,_,mem_image_of_mem _ hf,rfl⟩
    change (fun z => C.value (conn * conn) h z * C.secondWord f z x) ∈ _
    rw [← he]
    exact triple_mem (by decide) (typed_conn hu) (typed_conn hv) hx
  · have hh : C.value boxFamily h ∈ C.family boxFamily := mem_range_self h
    have hx : Typed C B [(.B,1),(.TB,0)] fun z => C.firstWord f z x := by
      rcases x with i | _
      · exact ⟨(.B,1),by simp,[i],rfl,f,hf,rfl⟩
      · exact ⟨(.TB,0),by simp,jet_zero (mem_image_of_mem _ hf)⟩
    change (fun z => C.value boxFamily h z * C.firstWord f z x) ∈ _
    rw [C.family_union,C.family_prod,C.family_prod,C.family_prod] at hh
    rcases hh with ⟨u,hu,v,hv,he⟩ | ⟨_,⟨u,hu,v,hv,rfl⟩,k,hk,he⟩ <;> rw [← he]
    · exact triple_mem (by decide) (typed_conn hu) (typed_rate hv) hx
    · exact quadruple_mem (by decide) (typed_conn hu) (typed_conn hv) (typed_conn hk) hx

end Rows

/-! ### The commutator -/

/-- The commutator `[□,Δ]f` as a list over the generators of the order one. The number of terms and
the bound of the coefficients are chosen before the setting. -/
theorem leaf_commutator_list : ∃ (N : ℕ) (b : ℝ), 0 ≤ b ∧
    ∀ {E : Type v} {H : Type w} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
      {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
      (C : Setting I g t) (B : Fin 3 → M → Mat), GeneratorData C B → ∀ f ∈ triple B,
        operatorComm C.box C.lap f ∈
          lists (contractions C B 1 ∪ productTerms C B 1) N b := by
  obtain ⟨c,hc⟩ := Connection.wave_laplacian_commutator.{u,v,w}
  obtain ⟨c₁,c₂,h₁⟩ := Connection.electric_skew_potential.{u,v,w}
  obtain ⟨K,hK,hK₁,hK₂⟩ : ∃ K : ℝ, 1 ≤ K ∧ (∀ h, |c h| ≤ K) ∧ ∀ i j h, |c₁ i j h| ≤ K := by
    have h₂ : 0 ≤ ∑ h, |c h| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h₃ : 0 ≤ ∑ x : Fin 3 × Fin 3 × (space * space).Index, |c₁ x.1 x.2.1 x.2.2| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    refine ⟨1 + ∑ h, |c h| + ∑ x : Fin 3 × Fin 3 × (space * space).Index, |c₁ x.1 x.2.1 x.2.2|,
      by linarith,fun h => ?_,fun i j h => ?_⟩
    · linarith [Finset.single_le_sum (f := fun h => |c h|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ h)]
    · linarith [Finset.single_le_sum (f := fun x : Fin 3 × Fin 3 × (space * space).Index =>
        |c₁ x.1 x.2.1 x.2.2|) (fun _ _ => abs_nonneg _) (Finset.mem_univ (i,j,h))]
  obtain ⟨n,hn⟩ : ∃ n, Fintype.card (space * space).Index ≤ n := ⟨_,le_rfl⟩
  obtain ⟨n',hn'⟩ : ∃ n, Fintype.card BoxIndex ≤ n := ⟨_,le_rfl⟩
  refine ⟨3 + (3 * (3 * (3 * 7)) + 3 * (3 * n)) + 3 + 12 + 3 + n',4 * K,by linarith,
    fun {E H M} _ _ _ _ _ _ {I} _ {g t} C B d f hf => ?_⟩
  obtain ⟨-,hU,hD,hE,-⟩ := h₁ C d.vacuum
  have four {x : ℝ} (h : x ≤ 1) : |(4:ℝ)| * x ≤ 4 * K := by
    rw [abs_of_pos four_pos]
    linarith
  have two {x : ℝ} (h : x ≤ K) : |(2:ℝ)| * x ≤ 4 * K := by
    rw [abs_of_pos two_pos]
    linarith
  have r₁ := Listed.neg (Listed.smul (boost_row (C := C) hf) 4 (four le_rfl))
  have r₂ := Listed.smul (electric_row (C := C) hn hK₂ hK hU hD hE hf) 2 (two le_rfl)
  have r₃ := Listed.smul (accel_row (C := C) hf) 4 (four le_rfl)
  have r₄ := Listed.smul (square_row (C := C) hf) 2 (two hK)
  have r₅ := Listed.smul (rate_row (C := C) hf) 2 (two hK)
  have r₆ : (fun z => ∑ h, c h * C.boxTerm f z h) ∈ lists (contractions C B 1 ∪ productTerms C B 1)
      n' (4 * K) := lists_mono subset_rfl hn' le_rfl
    (lists_combination c (fun h => (hK₁ h).trans (by linarith)) fun h => .inr (boxTerm_mem hf h))
  refine (congrArg (· ∈ lists _ _ (4 * K)) (funext fun z => ?_)).mpr (Listed.add
    (Listed.sub (Listed.sub (Listed.sub (Listed.sub r₁ r₂) r₃) r₄) r₅) r₆)
  refine (hc C d.vacuum d.coulomb f (triple_smooth d.smooth f hf) z).trans ?_
  rw [mul_assoc 2]
  rfl

/-- **Lemma** `st:fd178-1:leaf`. For `|W| = m-1` every entry of `d_W [□,Δ]B` is a real combination
of at most `N * generatorCount m` generators (Q) and (T) of the order `m`. The number `N` and the
bound of the coefficients do not depend on `m` and are chosen before the setting. -/
theorem leaf_commutator_word : ∃ (N : ℕ) (b : ℝ), 0 ≤ b ∧
    ∀ {E : Type v} {H : Type w} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
      {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
      (C : Setting I g t) (B : Fin 3 → M → Mat), GeneratorData C B →
        ∀ (m : ℕ) (W : List (Fin 3)), W.length + 1 = m → ∀ f ∈ triple B,
          dW C W (operatorComm C.box C.lap f) ∈
            lists (contractions C B m ∪ productTerms C B m) (N * generatorCount m) b := by
  obtain ⟨N,b,hb,h⟩ := leaf_commutator_list.{u,v,w}
  exact ⟨N,b,hb,fun C B d m W hW f hf => first_order_word d.smooth W hW (h C B d f hf)⟩

end Curvature.Recovery.ForcingClasses
