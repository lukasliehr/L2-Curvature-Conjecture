import Curvature.Connection.Equations.First
import Curvature.Recovery.CapProducts.Fields
import Curvature.Recovery.Order.LeafArrays

/-!
# Connection sources with uniform coefficients

Lemma `st:fd177-1:connection-sources`. The spatial source is the identity of
`st:a25-spatial-recovery:identity`, where each entry of `ΔA_i` has at most 150 signed terms. The
Cartan equation gives the 17 terms of an entry of `TA_i`. For `ΔA₀` the signed lists with at most
810 products are used. All representations hold on the slab for a vacuum Coulomb setting and are
then restricted to a cap.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Pointwise Topology
noncomputable section

namespace Curvature.Recovery.CapProducts

open Connection (D Family FrameAlgebra Mat Setting SignedList comm sign)
open Connection.Family (conn)
open Connection.FrameAlgebra (der pot temporalFamily)
open Harmonic (X laplacian)
open Recovery.SpatialSource (curlField laplacian_connection traceField trace_field_boost
  trace_field_space trace_field_zero)
open Strategy (Pair)

section Slab

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  (C : Setting I g t) (B : Cartan.Potential I M)

local notation "𝓔" => entries I (slabFrame C)

/-! ### The spatial source -/

/-- The families `P_1` and `A (dA)` of the entries of `ΔA`. -/
def spaceSource : Set (M → ℝ) :=
  𝓔 1 (curvatureField C) ∪ 𝓔 0 (spaceArray C) * 𝓔 1 (spaceArray C)

/-- The families `dA₀`, `P_0` and the products of the entries of `A` and `A₀`. -/
def rateSource : Set (M → ℝ) :=
  𝓔 1 (timeArray C) ∪ 𝓔 0 (curvatureField C) ∪ lowEntries C * lowEntries C

/-- The families `U_0 (dA,dA₀,TA)` and `U_0 U_0 U_0`. -/
def temporalSource : Set (M → ℝ) :=
  𝓔 0 (connectionArray C B) *
      (𝓔 1 (spaceArray C) ∪ 𝓔 1 (timeArray C) ∪ 𝓔 0 (spaceRate C)) ∪
    𝓔 0 (connectionArray C B) * 𝓔 0 (connectionArray C B) * 𝓔 0 (connectionArray C B)

/-- The trace `𝒟 = ∑ e_j A_j` has at most 18 products in each entry. -/
theorem trace_combo (hv : C.metric.Vacuum) (hc : C.Coulomb) (α β : Fin 4) :
    Combo (𝓔 0 (spaceArray C) * 𝓔 0 (spaceArray C)) 18 fun p => traceField C p α β := by
  have h₁ (b : Fin 3) : Combo (𝓔 0 (spaceArray C) * 𝓔 0 (spaceArray C)) 18
      (-(∑ j, C.beta j * C.k j b) - ∑ j, ∑ i, (fun p => C.r j p i b) * C.k j i) := by
    have hk := Combo.sum_const fun j : Fin 3 => (beta_combo C j).mul (k_combo C j b)
    have hr := Combo.sum_const fun j : Fin 3 => Combo.sum_const fun i : Fin 3 =>
      (r_combo C j i b).mul (k_combo C j i)
    exact (hk.neg.sub hr).mono Subset.rfl (by norm_num)
  have he (b : Fin 3) (p : M) :
      (-(∑ j, C.beta j * C.k j b) - ∑ j, ∑ i, (fun p => C.r j p i b) * C.k j i) p =
        -(∑ j, C.beta j p * C.k j b p) - ∑ j, ∑ i, C.r j p i b * C.k j i p := by
    simp only [Pi.sub_apply,Pi.neg_apply,Finset.sum_apply,Pi.mul_apply]
  refine Fin.cases ?_ (fun a => ?_) α <;> refine Fin.cases ?_ (fun b => ?_) β
  · have h : (fun p => traceField C p 0 0) = 0 := funext fun p => trace_field_zero C p
    rw [h]
    exact Combo.zero (by norm_num)
  · have h : (fun p => traceField C p 0 b.succ) = _ :=
      funext fun p => (trace_field_boost C p hv b).1.trans (he b p).symm
    rw [h]
    exact h₁ b
  · have h : (fun p => traceField C p a.succ 0) = _ :=
      funext fun p => (trace_field_boost C p hv a).2.trans (he a p).symm
    rw [h]
    exact h₁ a
  · have h : (fun p => traceField C p a.succ b.succ) =
        ∑ j, C.beta j * fun p => C.r j p a b := funext fun p => by
      rw [trace_field_space C p hc,Finset.sum_apply]
      rfl
    rw [h]
    exact (Combo.sum_const fun j : Fin 3 => (beta_combo C j).mul (r_combo C j a b)).mono
      Subset.rfl (by norm_num)

/-- The quadratic part `c_ji^h A_h - [A_j,A_i]` of `H_ji` has at most 14 products. -/
theorem curl_combo (j i : Fin 3) (α β : Fin 4) :
    Combo (𝓔 0 (spaceArray C) * 𝓔 0 (spaceArray C)) 14 fun p =>
      ∑ h : Fin 3, C.bracketEntry j i h p * C.A h.succ p α β -
        comm (C.A j.succ p) (C.A i.succ p) α β := by
  have h₁ := Combo.sum_const fun h : Fin 3 => (bracket_combo C j i h).mul (A_combo C h α β)
  have h₂ := comm_combo (A_combo C j) (A_combo C i) α β
  have he : (fun p => ∑ h : Fin 3, C.bracketEntry j i h p * C.A h.succ p α β -
      comm (C.A j.succ p) (C.A i.succ p) α β) =
      (∑ h : Fin 3, C.bracketEntry j i h * fun p => C.A h.succ p α β) -
        fun p => comm (C.A j.succ p) (C.A i.succ p) α β := funext fun p => by
    simp only [Pi.sub_apply,Finset.sum_apply,Pi.mul_apply]
  rw [he]
  exact (h₁.sub h₂).mono Subset.rfl (by norm_num)

/-- An entry of `ΔA_i` has at most 150 signed terms. -/
theorem lap_space_combo (hv : C.metric.Vacuum) (hc : C.Coulomb) (i : Fin 3) (α β : Fin 4) :
    Combo (spaceSource C) 150 (C.lap fun q => C.A i.succ q α β) := by
  let Q (j : Fin 3) (p : M) : ℝ := ∑ h : Fin 3, C.bracketEntry j i h p * C.A h.succ p α β -
    comm (C.A j.succ p) (C.A i.succ p) α β
  have hA := spaceArray_smooth C
  have hQ (j : Fin 3) : Combo (𝓔 0 (spaceArray C) * 𝓔 0 (spaceArray C)) 14 (Q j) :=
    curl_combo C j i α β
  have hQs (j : Fin 3) : SmoothScalar I (Q j) := (hQ j).smooth <| by
    rintro _ ⟨u,hu,v,hv,rfl⟩
    exact (slab_entries_smooth C hA u hu).mul (slab_entries_smooth C hA v hv)
  have hH (j : Fin 3) (p : M) : D I (C.e j.succ) (fun z => curlField C j i z α β) p =
      D I (C.e j.succ) (fun z => C.F j.succ i.succ z α β) p + D I (C.e j.succ) (Q j) p := by
    rw [← Connection.action_add (C.smooth_F _ _ _ _) (hQs j)]
    refine congrArg (fun f => D I (C.e j.succ) f p) (funext fun z => ?_)
    simp only [curlField,Q,Matrix.sub_apply,Matrix.add_apply,Matrix.sum_apply,Matrix.smul_apply,
      smul_eq_mul]
    ring
  have he : (C.lap fun q => C.A i.succ q α β) =
      ∑ j : Fin 3, (D I (C.e j.succ) (fun z => C.F j.succ i.succ z α β) + D I (C.e j.succ) (Q j)) +
        D I (C.e i.succ) (fun z => traceField C z α β) +
        ∑ j : Fin 3, ∑ h : Fin 3, C.bracketEntry j i h *
          D I (C.e h.succ) (fun z => C.A j.succ z α β) -
        ∑ j : Fin 3, C.beta j * D I (C.e j.succ) (fun z => C.A i.succ z α β) := by
    funext p
    have h := congrFun (congrFun (laplacian_connection C p i) α) β
    simp only [Connection.matrix,Matrix.of_apply,Matrix.sub_apply,Matrix.add_apply,Matrix.sum_apply,
      Matrix.smul_apply,smul_eq_mul,hH] at h
    simpa only [Pi.sub_apply,Pi.add_apply,Finset.sum_apply,Pi.mul_apply] using h
  rw [he]
  have hq : 𝓔 0 (spaceArray C) * 𝓔 1 (spaceArray C) ⊆ spaceSource C := subset_union_right
  have h₁ (j : Fin 3) : Combo (spaceSource C) 29
      (D I (C.e j.succ) (fun z => C.F j.succ i.succ z α β) + D I (C.e j.succ) (Q j)) :=
    ((((F_combo C j.succ i.succ α β).d (curvature_smooth C) j).mono subset_union_left le_rfl).add
      (((hQ j).d_product hA j).mono hq le_rfl)).mono Subset.rfl (by norm_num)
  have h₂ := ((trace_combo C hv hc α β).d_product hA i).mono hq le_rfl
  have h₃ := Combo.sum_const fun j : Fin 3 => Combo.sum_const fun h : Fin 3 =>
    ((bracket_combo C j i h).mul (dA_combo C h j α β)).mono hq le_rfl
  have h₄ := Combo.sum_const fun j : Fin 3 =>
    ((beta_combo C j).mul (dA_combo C j i α β)).mono hq le_rfl
  exact ((((Combo.sum_const h₁).add h₂).add h₃).sub h₄).mono Subset.rfl (by norm_num)

/-! ### The time derivative -/

/-- An entry of `TA_i` has at most 17 signed terms. -/
theorem rate_combo (i : Fin 3) (α β : Fin 4) :
    Combo (rateSource C) 17 (C.T fun q => C.A i.succ q α β) := by
  have he : (C.T fun q => C.A i.succ q α β) = D I (C.e i.succ) (fun z => C.A 0 z α β) +
      (fun p => C.F 0 i.succ p α β) + (C.a i * fun p => C.A 0 p α β) +
      (∑ l, C.R i l * fun p => C.A l.succ p α β) -
      fun p => comm (C.A 0 p) (C.A i.succ p) α β := by
    funext p
    have h := congrFun (congrFun (C.TA i p) α) β
    simp only [Connection.matrix,Matrix.of_apply,Matrix.sub_apply,Matrix.add_apply,Matrix.sum_apply,
      Matrix.smul_apply,smul_eq_mul] at h
    simpa only [Pi.sub_apply,Pi.add_apply,Finset.sum_apply,Pi.mul_apply] using h
  rw [he]
  have hA (l : Fin 3) := (A_combo C l α β).mono (S' := lowEntries C) subset_union_left le_rfl
  have hA' (l : Fin 3) (α β : Fin 4) :=
    (A_combo C l α β).mono (S' := lowEntries C) subset_union_left le_rfl
  have hT (α β : Fin 4) := (A₀_combo C α β).mono (S' := lowEntries C) subset_union_right le_rfl
  have ha := (a_combo C i).mono (S' := lowEntries C) subset_union_right le_rfl
  have hq : lowEntries C * lowEntries C ⊆ rateSource C := subset_union_right
  have h₁ := (dA₀_combo C i α β).mono (S' := rateSource C)
    (subset_union_left.trans subset_union_left) le_rfl
  have h₂ := (F_combo C 0 i.succ α β).mono (S' := rateSource C)
    (subset_union_right.trans subset_union_left) le_rfl
  have h₃ := (ha.mul (hT α β)).mono hq le_rfl
  have h₄ := Combo.sum_const fun l : Fin 3 => ((R_combo C i l).mul (hA l)).mono hq le_rfl
  have h₅ := (comm_combo hT (hA' i) α β).mono hq le_rfl
  exact ((((h₁.add h₂).add h₃).add h₄).sub h₅).mono Subset.rfl (by norm_num)

/-! ### The temporal source -/

/-- A signed list has its length as a budget. -/
theorem signed_combo {S : Family} {T : Set (M → ℝ)} (hT : ∀ i, Combo T 1 (C.value S i))
    (L : SignedList S) : Combo T L.length (C.signed L) := by
  induction L with
  | nil => exact Combo.zero (by simp)
  | cons x L ih =>
    have hx : Combo T 1 (((x.1 : ℤ) : ℝ) • C.value S x.2) := by
      have h := (hT x.2).smul ((x.1 : ℤ) : ℝ)
      rcases Int.units_eq_one_or x.1 with hx | hx <;> rw [hx] at h ⊢ <;> simpa using h
    have he : C.signed (x :: L) = ((x.1 : ℤ) : ℝ) • C.value S x.2 + C.signed L :=
      funext fun p => List.sum_cons
    rw [he,List.length_cons,Nat.cast_succ,add_comm (L.length : ℝ)]
    exact hx.add ih

theorem pot_combo (h : pot.Index) : Combo (lowEntries C) 1 (C.value pot h) := by
  rcases h with ⟨i,u,v⟩ | i
  · exact (A_combo C i u v).mono subset_union_left le_rfl
  · have he : C.value pot (.inr i) = C.a i := funext fun p => C.ev_a p i
    rw [he]
    exact (a_combo C i).mono subset_union_right le_rfl

theorem conn_combo (h : conn.Index) : Combo (lowEntries C) 1 (C.value conn h) := by
  rcases h with ⟨i,u,v⟩ | ⟨u,v⟩
  · exact (A_combo C i u v).mono subset_union_left le_rfl
  · exact (A₀_combo C u v).mono subset_union_right le_rfl

theorem der_combo (h : der.Index) :
    Combo (𝓔 1 (spaceArray C) ∪ 𝓔 1 (timeArray C) ∪ 𝓔 0 (spaceRate C)) 1 (C.value der h) := by
  rcases h with (⟨l,i,u,v⟩ | ⟨i,u,v⟩) | ⟨l,u,v⟩
  · exact (dA_combo C l i u v).mono (subset_union_left.trans subset_union_left) le_rfl
  · exact (TA_combo C i u v).mono subset_union_right le_rfl
  · exact (dA₀_combo C l u v).mono (subset_union_right.trans subset_union_left) le_rfl

theorem low_subset : lowEntries C ⊆ 𝓔 0 (connectionArray C B) :=
  union_subset space_entries time_entries

/-- The generators of the temporal list are products of independent entries. -/
theorem temporal_combo (h : temporalFamily.Index) :
    Combo (temporalSource C B) 1 (C.value temporalFamily h) := by
  have hl := low_subset C B
  rcases h with ⟨h₁,h₂⟩ | ⟨⟨h₁,h₂⟩,h₃⟩
  · have h := ((pot_combo C h₁).mono hl le_rfl).mul (der_combo C h₂)
    rw [one_mul] at h
    exact h.mono subset_union_left le_rfl
  · have h := (((pot_combo C h₁).mono hl le_rfl).mul ((pot_combo C h₂).mono hl le_rfl)).mul
      ((conn_combo C h₃).mono hl le_rfl)
    rw [one_mul,one_mul] at h
    exact h.mono subset_union_right le_rfl

/-- An entry of `ΔA₀` has at most 810 signed products. -/
theorem lap_time_combo (hv : C.metric.Vacuum) (hc : C.Coulomb) (α β : Fin 4) :
    Combo (temporalSource C B) 810 (C.lap fun q => C.A 0 q α β) := by
  obtain ⟨L,hL,-,h⟩ := Connection.temporal_connection
  have he : (C.lap fun q => C.A 0 q α β) = C.signed (L α β) := funext fun p =>
    (h C hv hc).1 α β p
  rw [he]
  exact (signed_combo C (temporal_combo C B) (L α β)).mono Subset.rfl (by exact_mod_cast hL α β)

/-! ### Arrays of lowered entries -/

theorem lap_space_represented (hv : C.metric.Vacuum) (hc : C.Coulomb) :
    Represented (spaceSource C) (18 * 150) (lapField C (spaceArray C)) := by
  have h : Represented (spaceSource C) (Fintype.card (Fin 3 × Pair) * 150)
      (lapField C (spaceArray C)) := .of_entries fun a => by
    have he : (fun p => lapField C (spaceArray C) p a) =
        fun p => sign a.2.val.1 * C.lap (fun q => C.A a.1.succ q a.2.val.1 a.2.val.2) p :=
      lap_const_mul C _ (C.smooth_A _ _ _)
    rw [he]
    exact (lap_space_combo C hv hc _ _ _).sign_mul _
  exact h

theorem rate_represented : Represented (rateSource C) (18 * 17) (spaceRate C) := by
  have h : Represented (rateSource C) (Fintype.card (Fin 3 × Pair) * 17) (spaceRate C) :=
    .of_entries fun a => by
      have he : (fun p => spaceRate C p a) =
          fun p => sign a.2.val.1 * C.T (fun q => C.A a.1.succ q a.2.val.1 a.2.val.2) p :=
        funext fun p => Connection.action_smul (C.smooth_A _ _ _) _ p
      rw [he]
      exact (rate_combo C _ _ _).sign_mul _
  exact h

theorem lap_time_represented (hv : C.metric.Vacuum) (hc : C.Coulomb) :
    Represented (temporalSource C B) (6 * 810) (lapField C (timeArray C)) := by
  have h : Represented (temporalSource C B) (Fintype.card (Unit × Pair) * 810)
      (lapField C (timeArray C)) := .of_entries fun a => by
    have he : (fun p => lapField C (timeArray C) p a) =
        fun p => sign a.2.val.1 * C.lap (fun q => C.A 0 q a.2.val.1 a.2.val.2) p :=
      lap_const_mul C _ (C.smooth_A _ _ _)
    rw [he]
    exact (lap_time_combo C B hv hc _ _).sign_mul _
  exact h

end Slab

end Curvature.Recovery.CapProducts
