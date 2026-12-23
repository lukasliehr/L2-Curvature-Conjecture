import Curvature.Connection.Curl.VacuumAlgebra
import Curvature.Recovery.Lists.Cartan
import Curvature.Recovery.Lists.Spatial

/-!
# The mixed commutator term

Lemma `st:fd171-1:mixed`. In vacuum every entry of `F_0l` is a signed sum of at most three entries
of the spatial curvature. The time Cartan identity for `T A_l`, this selection and the spatial
Cartan identity reduce `k_mj e_m (T A_l)` to contracted second derivatives `k_mj e_m e_s A_u`.
These split into generators of `𝒫` and products of the non-divergence table.
-/

open Matrix Set
open scoped ContDiff Manifold Topology Pointwise
noncomputable section

namespace Curvature.Recovery

open Connection (Family FrameAlgebra Mat Setting matD matD_apply matrix D evm ev ev_ext electricMap)
open Connection.Family CurlClasses

section Algebra

variable {B : Type*} [CommRing B] [Algebra ℝ B] (E : FrameAlgebra B)

/-- Each entry of `F_0l` is a combination of three entries of the spatial curvature, with
coefficients of modulus at most one. -/
def ElectricSelection : Prop := ∀ (l : Fin 3) (α β : Fin 4),
  ∃ (c : Fin 3 → ℝ) (s u : Fin 3 → Fin 3) (γ δ : Fin 3 → Fin 4), (∀ i, |c i| ≤ 1) ∧
    E.F 0 l.succ α β = ∑ i, c i • E.F (s i).succ (u i).succ (γ i) (δ i)

/-- The part of `k_mj e_m F_su` in the non-divergence table. -/
def spatialRest (j s u : Fin 3) : Matrix (Fin 4) (Fin 4) B :=
  contractedBracket E (fun m => E.k m j) s u - contractedBracket E (fun m => E.k m j) u s +
    ∑ m, E.k m j • matD (E.d m) (spaceRest E s u)

/-- The part of `k_mj e_m F_su` with generators of `𝒫`. -/
def spatialNull (j s u : Fin 3) : Matrix (Fin 4) (Fin 4) B :=
  contractedPrincipal E (fun m => E.k m j) s u - contractedPrincipal E (fun m => E.k m j) u s

theorem contracted_curvature (j s u : Fin 3) :
    ∑ m, E.k m j • matD (E.d m) (E.F s.succ u.succ) =
      spatialRest E j s u + spatialNull E j s u := by
  have h₁ := contracted_second E (fun m => E.k m j) s u
  have h₂ := contracted_second E (fun m => E.k m j) u s
  simp only [space_cartan E s u,map_add,map_sub,smul_add,smul_sub,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,h₁,h₂,spatialRest,spatialNull]
  abel

theorem spatialRest_unitMat (j s u : Fin 3) :
    UnitMat E (conn * conn * (space.d + time.d)) 120 (spatialRest E j s u) :=
  (((contractedBracket_list (fun m => k_list E m j) s u).sub
    (contractedBracket_list (fun m => k_list E m j) u s)).add
    (UnitMat.sum fun m => (k_list E m j).scalar (d_spaceRest E s u m))).into _ 120

theorem spatialNull_list (j s u : Fin 3) (γ δ : Fin 4) :
    Listed (nullSet E) 4 1 (spatialNull E j s u γ δ) := by
  have hk (m : Fin 3) : E.k m j = (-1:ℝ) • E.A m.succ 0 j.succ := by
    rw [E.entry_k',neg_one_smul,neg_neg]
  exact (contractedPrincipal_list (by simp) hk s u γ δ).sub
    (contractedPrincipal_list (by simp) hk u s γ δ)

variable {E}

/-- The expansion of the mixed term in a frame algebra with a selection for `F_0l`. -/
theorem mixed_expansion (he : ElectricSelection E) (j l : Fin 3) :
    ∃ N P : Matrix (Fin 4) (Fin 4) B, (∀ α β, Listed (E.family source) 453 2 (N α β)) ∧
      (∀ α β, Listed (nullSet E) 12 2 (P α β)) ∧
      -(2:ℝ) • ∑ m, E.k m j • matD (E.d m) (matD E.T (E.A l.succ)) = N + P := by
  choose c s u γ δ hc hF using he l
  let N₁ : Matrix (Fin 4) (Fin 4) B := ∑ m, E.k m j • (matD (E.d m) (matD (E.d l) (E.A 0)) +
    matD (E.d m) (timeRest E l))
  let N₂ : Matrix (Fin 4) (Fin 4) B := Matrix.of fun α β =>
    ∑ i, c α β i • spatialRest E j (s α β i) (u α β i) (γ α β i) (δ α β i)
  let P₂ : Matrix (Fin 4) (Fin 4) B := Matrix.of fun α β =>
    ∑ i, c α β i • spatialNull E j (s α β i) (u α β i) (γ α β i) (δ α β i)
  have h₁ : UnitMat E source 93 N₁ :=
    (UnitMat.sum fun m => (k_list E m j).scalar
      ((((time_mat E).d l).d m).add (d_timeRest E l m))).into source 93
  have h₂ : UnitMat E source 360 N₂ := by
    have h : UnitMat E (conn * conn * (space.d + time.d)) (3 * 120) N₂ := fun α β =>
      Listed.sum_fin fun i => (spatialRest_unitMat E j _ _ _ _).smul _ (by
        rw [mul_one]
        exact hc α β i)
    exact h.into source 360
  have hN : UnitMat E source 453 (N₁ + N₂) := (h₁.add h₂).into source 453
  have hP (α β : Fin 4) : Listed (nullSet E) 12 1 (P₂ α β) :=
    Listed.sum_fin (k := 3) (N := 4) fun i => (spatialNull_list E j _ _ _ _).smul _ (by
      rw [mul_one]
      exact hc α β i)
  refine ⟨-(2:ℝ) • (N₁ + N₂),-(2:ℝ) • P₂,hN.scale (by norm_num),
    fun α β => (hP α β).smul _ (by norm_num),?_⟩
  rw [← smul_add]
  congr 1
  have hs : ∑ m, E.k m j • matD (E.d m) (E.F 0 l.succ) = N₂ + P₂ := by
    ext α β
    have hi (i : Fin 3) := congrArg
      (fun U : Matrix (Fin 4) (Fin 4) B => c α β i • U (γ α β i) (δ α β i))
      (contracted_curvature E j (s α β i) (u α β i))
    simp only [Matrix.sum_apply,Matrix.add_apply,Matrix.smul_apply,matD_apply,smul_add] at hi
    simp only [N₂,P₂,Matrix.sum_apply,Matrix.add_apply,Matrix.smul_apply,matD_apply,
      Matrix.of_apply,hF,map_sum,Derivation.map_smul,← Finset.sum_add_distrib,← hi]
    simp only [Finset.smul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ =>
      smul_comm (E.k m j) (c α β i) _
  rw [add_assoc,← hs,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [time_cartan E l,map_add,map_add,← smul_add]
  congr 1
  abel

end Algebra

section Setting

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} (C : Setting I g t)

/-- The vacuum curvature algebra selects the entries of `F_0l`. -/
theorem electric_selection (hv : C.metric.Vacuum) : ElectricSelection C.algebra := by
  intro l
  have hF (μ ν α β : Fin 4) (p : M) : ev I p (C.algebra.F μ ν α β) = C.F μ ν p α β :=
    congrArg (fun U : Mat => U α β) (C.evm_F (p := p) μ ν)
  have hr (p : M) (α β : Fin 4) : C.F 0 l.succ p α β = electricMap l (C.spatialF p) α β :=
    congrArg (fun U : Mat => U α β) (C.electric_recovery l hv p)
  intro α β
  refine Fin.cases ?_ (fun a => ?_) α <;> refine Fin.cases ?_ (fun b => ?_) β
  · refine ⟨0,0,0,0,0,by simp,ev_ext fun p => ?_⟩
    rw [hF,hr,Connection.electricMap_zero]
    simp
  · refine ⟨fun _ => -1,id,fun _ => l,Fin.succ,fun _ => b.succ,by simp,ev_ext fun p => ?_⟩
    rw [hF,hr,Connection.electricMap_right]
    simp only [neg_smul,one_smul,Finset.sum_neg_distrib,map_neg,map_sum,hF]
    rfl
  · refine ⟨fun _ => -1,id,fun _ => l,Fin.succ,fun _ => a.succ,by simp,ev_ext fun p => ?_⟩
    rw [hF,hr,Connection.electricMap_left]
    simp only [neg_smul,one_smul,Finset.sum_neg_distrib,map_neg,map_sum,hF]
    rfl
  · refine ⟨![-1,0,0],fun _ => a,fun _ => b,fun _ => 0,fun _ => l.succ,
      Fin.forall_fin_succ.mpr ⟨by simp,by simp [Fin.forall_fin_two]⟩,ev_ext fun p => ?_⟩
    rw [hF,hr,Connection.electricMap_space]
    simp only [Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons,zero_smul,add_zero,neg_smul,one_smul,map_neg,hF]
    rfl

/-- **Lemma** `st:fd171-1:mixed`. In a Ricci flat maximal setting, `-2 ∑ k_mj e_m (T A_l)` is the
sum of a smooth matrix with at most 453 products from the non-divergence table and a smooth matrix
with at most twelve generators from `𝒫`, both with coefficients of modulus at most two. -/
theorem mixed_term (hv : C.metric.Vacuum) (j l : Fin 3) :
    ∃ N P : M → Mat, (∀ α β, SmoothScalar I fun p => N p α β) ∧
      (∀ α β, SmoothScalar I fun p => P p α β) ∧ MatrixLists (C.family source) 453 2 N ∧
      MatrixLists (nullProducts C) 12 2 P ∧
      ∀ p, ∑ m : Fin 3, (-2 * C.k m j p) •
        matrix (D I (C.e m.succ)) (matrix C.T (C.A l.succ)) p = N p + P p := by
  obtain ⟨N,P,hN,hP,h⟩ := mixed_expansion (electric_selection C hv) j l
  refine ⟨fun p => evm I p N,fun p => evm I p P,smooth_evm N,smooth_evm P,
    matrixLists_of_algebra C hN,nullMatrix_of_algebra C hP,fun p => ?_⟩
  have h := congrArg (evm I p) h
  rw [map_add] at h
  rw [← h]
  simp only [frame_ev,Finset.smul_sum,smul_smul]

end Setting

end Curvature.Recovery
