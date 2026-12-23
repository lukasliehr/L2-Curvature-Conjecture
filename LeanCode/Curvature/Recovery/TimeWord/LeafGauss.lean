import Curvature.Algebra.ThreeDimensional
import Curvature.Connection.Curl.VacuumAlgebra
import Curvature.Recovery.TimeWord.Conversion

/-!
# Gauss, Codazzi and Ricci equations in the leaf frame

For Lemma `st:a25-cap-data:conversion`. The intrinsic curvature of a leaf is computed from the
rotation entries, and Cartan's identity gives the spacetime curvature from the same entries and the
boosts. Their difference is the Gauss equation. The single-normal block is the antisymmetric part
of `∇k`. In vacuum the trace gives `Ric(g)_{il} = -(F_{0i})^0_l + (k²)_{il}`. Both derivatives exist
on the full tangent space of the leaf, so the equations hold directly at its faces.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Recovery.Conversion

open Connection (D Level Setting comm matrix sign_zero sign_succ)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ} (C : Setting I g t)
  {K N : Type*} [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
  {J : ModelWithCorners ℝ Harmonic.X K} [IsManifold J ∞ N] {s : ℝ} {j : N → M}
  (L : Level I J t s j)

/-! ### The tensors on the leaf -/

/-- The second form of the leaf as a covariant tensor. -/
def secondTensor (J : ModelWithCorners ℝ Harmonic.X K) [IsManifold J ∞ N] (j : N → M) :
    Cap.Ambient J N 0 2 :=
  Connection.External.two J fun q => (C.leafK J j q).toBilinForm

/-- The intrinsic Ricci tensor of the leaf. -/
def ricciTensor : Cap.Ambient J N 0 2 := (C.spatial L).toSmoothMetric.ricciJetTensor 0

/-- The covariant derivative `∇k` with the derivative slot first. -/
def derivativeTensor : Cap.Ambient J N 0 3 :=
  (Cap.jets L.atlas (C.spatial L).toSmoothMetric (C.regular_leafK L (finBasis ℝ Harmonic.X)) 1).val

theorem second_component (v : Fin 2 → Fin 3) (p : N) :
    component C L (secondTensor C J j) v p = C.k (v 0) (v 1) (j p) := by
  letI := tangent_finite J p
  rw [component,Tensor.components_eq_evaluate,secondTensor,Connection.External.two,
    Tensor.ofBilinear_apply]
  exact C.leafK_entry L p (v 0) (v 1)

theorem ricci_component (v : Fin 2 → Fin 3) (p : N) :
    component C L (ricciTensor C L) v p =
      C.leafRicci L p (C.leafE J j (v 0) p) (C.leafE J j (v 1) p) := by
  letI := tangent_finite J p
  rw [component,Tensor.components_eq_evaluate,← Tensor.covariant_apply,ricciTensor,
    SmoothMetric.ricciJetTensor,LinearEquiv.apply_symm_apply,Setting.leafRicci,
    SmoothMetric.ricciValue]
  refine congrArg ((C.spatial L).toSmoothMetric.ricciJet 0 p) (funext fun i => ?_)
  rw [Function.comp_apply,C.leafFrame_apply L]
  fin_cases i <;> rfl

/-- The components `[∇k]_{iab} = e_i k_{ab} - r_i^c_a k_{cb} - r_i^c_b k_{ac}`. -/
theorem derivative_component (i a b : Fin 3) (p : N) :
    component C L (derivativeTensor C L) ![i,a,b] p =
      D J (C.leafE J j i) (fun q => C.k a b (j q)) p -
        ∑ c, C.r i (j p) c a * C.k c b (j p) - ∑ c, C.r i (j p) c b * C.k a c (j p) := by
  have h := entry_derivative L.atlas (C.spatial L).toSmoothMetric
    (ρ := fun l a i q => C.r l (j q) a i) (fun l i p => C.leafDerivative_frame L p l i)
    (C.regular_leafK L (finBasis ℝ Harmonic.X)) (C.smooth_leafE L) i ![a,b] p
  have h₂ (v : Fin 2 → Fin 3) : component C L (Connection.External.two J
      fun q => (C.leafK J j q).toBilinForm) v = fun q => C.k (v 0) (v 1) (j q) :=
    funext (second_component C L v)
  rw [entry_component C L,entry_component C L,Fin.sum_univ_two] at h
  simp only [h₂] at h
  exact h.trans (sub_sub _ _ _).symm

/-! ### The intrinsic curvature -/

/-- The intrinsic curvature of the leaf in its frame. -/
def leafCurvature (p : N) : FourArray Spatial := fun i l a b =>
  (C.spatial L).toSmoothMetric.four p (C.leafE J j i p) (C.leafE J j l p) (C.leafE J j a p)
    (C.leafE J j b p)

theorem leafCurvature_symm (p : N) : PairSymm (leafCurvature C L p) :=
  ⟨⟨fun _ _ _ _ => (C.spatial L).toSmoothMetric.four_swap_first _ _ _ _,
    fun _ _ _ _ => (C.spatial L).toSmoothMetric.four_swap_last _ _ _ _⟩,
    fun _ _ _ _ => (C.spatial L).toSmoothMetric.pair_symmetry _ _ _ _⟩

/-- The Ricci contraction of the intrinsic curvature. -/
theorem leafCurvature_ricci (p : N) (i l : Fin 3) :
    spatialRicci (leafCurvature C L p) i l = component C L (ricciTensor C L) ![i,l] p := by
  have h := ((C.spatial L).toSmoothMetric.signed_traces (p := p) (b := C.leafFrame L p)
    (ε := fun _ => 1) (by simp) fun i k => C.leafFrame_orthonormal L p i k).1
      (C.leafE J j i p) (C.leafE J j l p)
  simp only [one_mul,C.leafFrame_apply L] at h
  rw [ricci_component]
  exact h.symm

theorem connection_entry (l i a : Fin 3) (p : N) :
    inducedField J I j g p ((C.spatial L).vectorDerivative (C.leafE J j i) p (C.leafE J j l p))
      (C.leafE J j a p) = C.r l (j p) a i := by
  rw [C.leafDerivative_frame L,map_sum,sum_apply]
  simp only [map_smul,smul_apply,smul_eq_mul,C.leafE_gram L,mul_ite,mul_one,
    mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]

private theorem second_entry (i l a b : Fin 3) (p : N) :
    inducedField J I j g p ((C.spatial L).vectorDerivative
      (fun q => (C.spatial L).vectorDerivative (C.leafE J j b) q (C.leafE J j l q)) p
        (C.leafE J j i p)) (C.leafE J j a p) =
      D J (C.leafE J j i) (fun q => C.r l (j q) a b) p -
        ∑ c, C.r l (j p) c b * C.r i (j p) c a := by
  have h := (C.spatial L).toSmoothMetric.pair_deriv
    ((C.spatial L).toSmoothMetric.smooth_vectorDerivative L.atlas (C.smooth_leafE L l)
      (C.smooth_leafE L b)) (C.smooth_leafE L a) p (C.leafE J j i p)
  have h₁ : (fun q => inducedField J I j g q ((C.spatial L).vectorDerivative (C.leafE J j b) q
      (C.leafE J j l q)) (C.leafE J j a q)) = fun q => C.r l (j q) a b :=
    funext fun q => connection_entry C L l b a q
  have h₂ : inducedField J I j g p ((C.spatial L).vectorDerivative (C.leafE J j b) p
      (C.leafE J j l p)) ((C.spatial L).vectorDerivative (C.leafE J j a) p (C.leafE J j i p)) =
        ∑ c, C.r l (j p) c b * C.r i (j p) c a := by
    rw [C.leafDerivative_frame L p i a,map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_smul,connection_entry C L,smul_eq_mul,mul_comm]
  rw [h₁,h₂] at h
  exact eq_sub_of_add_eq h.symm

/-- The intrinsic curvature in terms of the rotation entries. -/
theorem leafCurvature_eq (i l a b : Fin 3) (p : N) : leafCurvature C L p i l a b =
    (D J (C.leafE J j i) (fun q => C.r l (j q) a b) p - ∑ c, C.r l (j p) c b * C.r i (j p) c a) -
      (D J (C.leafE J j l) (fun q => C.r i (j q) a b) p -
        ∑ c, C.r i (j p) c b * C.r l (j p) c a) -
      ∑ c, (C.r i (j p) c l - C.r l (j p) c i) * C.r c (j p) a b := by
  have h := Cartan.mixed_commutator L.atlas (C.spatial L).toSmoothMetric isOpen_univ (mem_univ p)
    (fun q _ => C.smooth_leafE L i q) (fun q _ => C.smooth_leafE L l q)
    (fun q _ => C.smooth_leafE L b q)
  have hb : Cartan.cov (C.spatial L).toSmoothMetric
      (VectorField.mlieBracket J (C.leafE J j i) (C.leafE J j l)) (C.leafE J j b) p =
        ∑ c, (C.r i (j p) c l - C.r l (j p) c i) •
          (C.spatial L).vectorDerivative (C.leafE J j b) p (C.leafE J j c p) := by
    rw [Cartan.cov,← Cartan.torsion (C.spatial L).toSmoothMetric,Cartan.cov,Cartan.cov,
      C.leafDerivative_frame L,C.leafDerivative_frame L,← Finset.sum_sub_distrib,map_sum]
    exact Finset.sum_congr rfl fun c _ => by rw [← sub_smul,map_smul]
  rw [leafCurvature,SmoothMetric.lower_mixed,h,hb,map_sub,map_sub,sub_apply,
    sub_apply,map_sum,sum_apply]
  refine congrArg₂ (· - ·) (congrArg₂ (· - ·) (second_entry C L i l a b p)
    (second_entry C L l i a b p)) (Finset.sum_congr rfl fun c _ => ?_)
  rw [map_smul,smul_apply,connection_entry C L,smul_eq_mul]

/-! ### Restriction of the spacetime curvature -/

include L in
private theorem frame_derivative (i l : Fin 3) (α β : Fin 4) (p : N) :
    D I (C.e i.succ) (fun z => C.A l.succ z α β) (j p) =
      D J (C.leafE J j i) (fun q => C.A l.succ (j q) α β) p :=
  (C.leaf_directional L (C.smooth_A l.succ α β) i p).symm

include L in
private theorem spatial_F (i l : Fin 3) (α β : Fin 4) (p : N) :
    C.F i.succ l.succ (j p) α β =
      D J (C.leafE J j i) (fun q => C.A l.succ (j q) α β) p -
        D J (C.leafE J j l) (fun q => C.A i.succ (j q) α β) p -
        (∑ c, (C.r i (j p) c l - C.r l (j p) c i) * C.A c.succ (j p) α β) +
        ((C.A i.succ (j p) α 0 * C.A l.succ (j p) 0 β +
          ∑ c : Fin 3, C.A i.succ (j p) α c.succ * C.A l.succ (j p) c.succ β) -
        (C.A l.succ (j p) α 0 * C.A i.succ (j p) 0 β +
          ∑ c : Fin 3, C.A l.succ (j p) α c.succ * C.A i.succ (j p) c.succ β)) := by
  have hc : (∑ c, C.structureCoeff i.succ l.succ c (j p) • C.A c (j p)) α β =
      ∑ c : Fin 3, (C.r i (j p) c l - C.r l (j p) c i) * C.A c.succ (j p) α β := by
    rw [Matrix.sum_apply,Fin.sum_univ_succ,(C.spatial_structure i l (j p)).1,zero_smul,
      Matrix.zero_apply,zero_add]
    exact Finset.sum_congr rfl fun c _ => by
      rw [Matrix.smul_apply,(C.spatial_structure i l (j p)).2,smul_eq_mul]
  have hm (A B : Matrix (Fin 4) (Fin 4) ℝ) : (A * B) α β =
      A α 0 * B 0 β + ∑ c : Fin 3, A α c.succ * B c.succ β := by
    rw [Matrix.mul_apply,Fin.sum_univ_succ]
  refine (congrFun (congrFun (C.cartan_frame i.succ l.succ (j p)) α) β).trans ?_
  rw [← hc,← hm,← hm,← frame_derivative C L,← frame_derivative C L]
  rfl

/-- **The Gauss equation** `(F_{il})^a_b = Riem_{ilab} + k_{ia} k_{lb} - k_{la} k_{ib}`. -/
theorem gauss (i l a b : Fin 3) (p : N) : C.F i.succ l.succ (j p) a.succ b.succ =
    leafCurvature C L p i l a b + C.k i a (j p) * C.k l b (j p) -
      C.k l a (j p) * C.k i b (j p) := by
  have h₁ (m : Fin 3) : C.A m.succ (j p) a.succ 0 = -C.k m a (j p) :=
    (C.spatial_boost m a (j p)).2.1
  have h₂ (m : Fin 3) : C.A m.succ (j p) 0 b.succ = -C.k m b (j p) :=
    (C.spatial_boost m b (j p)).1
  have h₃ (m m' : Fin 3) : ∑ c : Fin 3, C.A m.succ (j p) a.succ c.succ *
      C.A m'.succ (j p) c.succ b.succ = -∑ c, C.r m' (j p) c b * C.r m (j p) c a := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hs : C.A m.succ (j p) a.succ c.succ = -C.r m (j p) c a :=
      (C.skew_entries (j p) (C.e m.succ (j p))).2.1 a c
    rw [hs,neg_mul,mul_comm]
    rfl
  have h₄ (m : Fin 3) (q : N) : C.A m.succ (j q) a.succ b.succ = C.r m (j q) a b := rfl
  rw [spatial_F C L,leafCurvature_eq C L,h₃,h₃,h₁,h₁,h₂,h₂]
  simp only [h₄]
  ring

/-- **The Codazzi equation** `(F_{il})^0_b = -([∇k]_{ilb} - [∇k]_{lib})`. -/
theorem codazzi (i l b : Fin 3) (p : N) : C.F i.succ l.succ (j p) 0 b.succ =
    -(component C L (derivativeTensor C L) ![i,l,b] p -
      component C L (derivativeTensor C L) ![l,i,b] p) := by
  have h₁ (m : Fin 3) (q : N) : C.A m.succ (j q) 0 b.succ = -C.k m b (j q) :=
    (C.spatial_boost m b (j q)).1
  have h₂ (m : Fin 3) : C.A m.succ (j p) 0 0 = 0 := (C.skew_entries (j p) (C.e m.succ (j p))).1
  have h₃ (m m' : Fin 3) : ∑ c : Fin 3, C.A m.succ (j p) 0 c.succ *
      C.A m'.succ (j p) c.succ b.succ = -∑ c, C.r m' (j p) c b * C.k m c (j p) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [(C.spatial_boost m c (j p)).1,neg_mul,mul_comm]
    rfl
  have h₄ (m m' : Fin 3) : D J (C.leafE J j m) (fun q => -C.k m' b (j q)) p =
      -D J (C.leafE J j m) (fun q => C.k m' b (j q)) p :=
    DFunLike.congr_fun (mvfderiv_neg (I := J) (g := fun q => C.k m' b (j q)) (x := p)) _
  have h₅ : ∑ c, (C.r i (j p) c l - C.r l (j p) c i) * -C.k c b (j p) =
      ∑ c, C.r l (j p) c i * C.k c b (j p) - ∑ c, C.r i (j p) c l * C.k c b (j p) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun c _ => by ring
  rw [spatial_F C L,h₃,h₃,h₂,h₂,derivative_component C L,derivative_component C L]
  simp only [h₁,h₄,h₅]
  ring

/-- **The vacuum trace** `Ric(g)_{il} = -(F_{0i})^0_l + (k²)_{il}`. -/
theorem ricci_vacuum (hv : C.metric.Vacuum) (i l : Fin 3) (p : N) :
    component C L (ricciTensor C L) ![i,l] p =
      -C.F 0 i.succ (j p) 0 l.succ + C.kSq i l (j p) := by
  have h := C.ricci_trace_F (j p) i.succ l.succ
  have h₀ : C.metric.ricciValue (j p) (C.e i.succ (j p)) (C.e l.succ (j p)) = 0 := by
    rw [SmoothMetric.ricciValue,hv (j p)]
    rfl
  have h₁ : ∑ c : Fin 3, C.F c.succ i.succ (j p) c.succ l.succ =
      component C L (ricciTensor C L) ![i,l] p - C.kSq i l (j p) := by
    simp only [gauss C L]
    rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.sum_mul,C.trace_zero (j p),
      zero_mul,add_zero,← leafCurvature_ricci C L]
    rfl
  rw [h₀,Fin.sum_univ_succ,h₁] at h
  linarith

end Curvature.Recovery.Conversion
