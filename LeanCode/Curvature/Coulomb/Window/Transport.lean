import Curvature.Cartan.CurvatureSign.Vectors
import Curvature.Connection.Setting.Projection

/-!
# Transport of the rotational connection

Lemma `st:coulomb:transport`. The frame is defined on an open set of the foliation and satisfies
`D_T F_i = a_i T`. For a smooth field `S = φ T` the metric product rule and the definition of the
curvature give `S(Γ(X)) - Γ([S,X])` for every smooth X. The case `φ = 1` is the Lie derivative
along T, and the case `φ = n` applies to the time field of a normal coordinate chart.
-/

open Filter Module Set Manifold IsManifold VectorField
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Coulomb.Transport

open Chart
open Cartan (VectorSmoothOn cov cov_smooth mixed_commutator)
open Connection (Setting)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} {O : Set M} {p : M} {X Y : ∀ q : M, TangentSpace I q}

section Calculus

/-- Functions with smooth open extensions in the charts at the points of a set. -/
def ScalarSmoothOn (I : ModelWithCorners ℝ E H) (f : M → ℝ) (O : Set M) : Prop :=
  ∀ p ∈ O, ∀ a, p ∈ (extChartAt I a).source → ∃ τ D, ScalarRepresentative I f a p τ D

theorem pair_smooth (hg : SmoothMetric I g) (hX : VectorSmoothOn I X O)
    (hY : VectorSmoothOn I Y O) : ScalarSmoothOn I (fun q => g q (X q) (Y q)) O := by
  intro p hp a ha
  obtain ⟨_,_,A⟩ := hg.local_extension p a ha
  obtain ⟨_,_,B⟩ := hX p hp a ha
  obtain ⟨_,_,C⟩ := hY p hp a ha
  exact ⟨_,_,ScalarRepresentative.pair A B C⟩

/-- Metric compatibility for smooth fields on an open set. -/
theorem pair_deriv (hg : SmoothMetric I g) (hX : VectorSmoothOn I X O)
    (hY : VectorSmoothOn I Y O) (hp : p ∈ O) (v : TangentSpace I p) :
    mvfderiv I (fun q => g q (X q) (Y q)) p v =
      g p (hg.vectorDerivative X p v) (Y p) + g p (X p) (hg.vectorDerivative Y p v) := by
  obtain ⟨_,A⟩ := hg.representative_spec p
  obtain ⟨_,_,B⟩ := hX p hp p A.source
  obtain ⟨_,_,C⟩ := hY p hp p A.source
  have R := ScalarRepresentative.pair A B C
  have hx := (B.smooth.contDiffAt (B.isOpen.mem_nhds B.mem)).differentiableAt (by simp)
  have hy := (C.smooth.contDiffAt (C.isOpen.mem_nhds C.mem)).differentiableAt (by simp)
  rw [R.deriv A.source R.mem,ContinuousLinearMap.comp_apply,
    A.metric.vector_compatible A.mem _ hx hy,← A.eval A.source A.mem,
    ← A.eval A.source A.mem (X p),SmoothMetric.vectorDerivative,SmoothMetric.vectorDerivative,
    B.vectorDerivativeInChart_apply A.source,C.vectorDerivativeInChart_apply A.source,
    (chartD_invertible I A.source).self_apply_inverse,
    (chartD_invertible I A.source).self_apply_inverse,B.eval A.source B.mem,C.eval A.source C.mem]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem constant_deriv {f : M → ℝ} {c : ℝ} (hO : IsOpen O) (hp : p ∈ O) (h : ∀ q ∈ O, f q = c)
    (v : TangentSpace I p) : mvfderiv I f p v = 0 := by
  have he : f =ᶠ[𝓝 p] fun _ => c := by
    filter_upwards [hO.mem_nhds hp] with q hq using h q hq
  rw [mvfderiv,he.mfderiv_eq,mfderiv_const]
  rfl

/-- If a pairing is constant on an open set, the two derivative terms cancel. -/
theorem pair_constant (hg : SmoothMetric I g) (hO : IsOpen O) (hX : VectorSmoothOn I X O)
    (hY : VectorSmoothOn I Y O) {c : ℝ} (h : ∀ q ∈ O, g q (X q) (Y q) = c) (hp : p ∈ O)
    (v : TangentSpace I p) :
    g p (hg.vectorDerivative X p v) (Y p) + g p (X p) (hg.vectorDerivative Y p v) = 0 :=
  (pair_deriv hg hX hY hp v).symm.trans (constant_deriv hO hp h v)

omit [IsManifold I ∞ M] in
theorem mixed_smul [IsManifold I 1 M] (hg : SmoothMetric I g) (p : M) (c : ℝ)
    (u v w : TangentSpace I p) : hg.mixed p (c • u) v w = c • hg.mixed p u v w := by
  simp only [SmoothMetric.mixed,map_smul,_root_.smul_apply]

end Calculus

/-- A smooth adapted frame `(T,F₁,F₂,F₃)` on an open set, with `D_T F_i = a_i T` and
`a_i = 𝐠(D_T T,F_i)`. -/
structure FermiFrame (C : Setting I g t) (O : Set M)
    (F : Fin 3 → ∀ q : M, TangentSpace I q) : Prop where
  isOpen : IsOpen O
  smooth : ∀ i, VectorSmoothOn I (F i) O
  adapted : ∀ q ∈ O, ∀ i, g q (normal I g t q) (F i q) = 0
  orthonormal : ∀ q ∈ O, ∀ i j, g q (F i q) (F j q) = if i = j then 1 else 0
  fermi : ∀ q ∈ O, ∀ i, C.metric.vectorDerivative (F i) q (normal I g t q) =
    g q (C.acceleration q) (F i q) • normal I g t q

/-- The external one-form `Γ_ab(X) = 𝐠(D_X F_b,F_a)` on spacetime vectors. -/
def form (C : Setting I g t) (F : Fin 3 → ∀ q : M, TangentSpace I q) (q : M) :
    TangentSpace I q →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ where
  toFun v := Matrix.of fun a b => g q (C.metric.vectorDerivative (F b) q v) (F a q)
  map_add' u v := by
    ext a b
    simp only [Matrix.of_apply,Matrix.add_apply,map_add,_root_.add_apply]
  map_smul' c v := by
    ext a b
    simp only [Matrix.of_apply,Matrix.smul_apply,map_smul,_root_.smul_apply,RingHom.id_apply]

namespace FermiFrame

variable {C : Setting I g t} {F : Fin 3 → ∀ q : M, TangentSpace I q} (h : FermiFrame C O F)

omit h in
theorem form_apply (q : M) (v : TangentSpace I q) (a b : Fin 3) :
    form C F q v a b = g q (C.metric.vectorDerivative (F b) q v) (F a q) := rfl

theorem normal_smooth (C : Setting I g t) (O : Set M) : VectorSmoothOn I (normal I g t) O :=
  fun p _ => C.metric.smooth_normal C.clock C.timelike p

include h

/-- The entries of `Γ(X)` are smooth for a smooth field X. -/
theorem form_smooth (hX : VectorSmoothOn I X O) (a b : Fin 3) :
    ScalarSmoothOn I (fun q => form C F q (X q) a b) O :=
  pair_smooth C.metric.toSmoothMetric
    (cov_smooth C.atlas C.metric.toSmoothMetric h.isOpen hX (h.smooth b)) (h.smooth a)

/-- The values are skew. -/
theorem form_skew (hp : p ∈ O) (v : TangentSpace I p) (a b : Fin 3) :
    form C F p v b a = -form C F p v a b := by
  have hc := pair_constant C.metric.toSmoothMetric h.isOpen (h.smooth a) (h.smooth b)
    (fun q hq => h.orthonormal q hq a b) hp v
  rw [C.metric.symm p (F a p)] at hc
  exact eq_neg_of_add_eq_zero_left hc

/-- The Fermi equation gives `Γ(T) = 0`. -/
theorem form_normal (hp : p ∈ O) : form C F p (normal I g t p) = 0 := by
  ext a b
  rw [form_apply,h.fermi p hp b,map_smul,_root_.smul_apply,h.adapted p hp a,smul_zero]
  rfl

/-- `𝐠(D_X F_i,T) = k(X,F_i)`. -/
theorem normal_part (hp : p ∈ O) (v : TangentSpace I p) (i : Fin 3) :
    g p (C.metric.vectorDerivative (F i) p v) (normal I g t p) = C.second p v (F i p) := by
  have hc := pair_constant C.metric.toSmoothMetric h.isOpen (normal_smooth C O) (h.smooth i)
    (fun q hq => h.adapted q hq i) hp v
  rw [C.metric.symm p,Setting.second,SmoothMetric.secondForm]
  linarith

/-- The derivative of `Γ(X)` along a smooth field `S = φ T`. -/
theorem transport {S : ∀ q : M, TangentSpace I q} {φ : M → ℝ} (hS : VectorSmoothOn I S O)
    (hX : VectorSmoothOn I X O) (hφ : ∀ q ∈ O, S q = φ q • normal I g t q) (hp : p ∈ O)
    (a b : Fin 3) :
    mvfderiv I (fun q => form C F q (X q) a b) p (S p) -
        form C F p (mlieBracket I S X p) a b =
      φ p * (g p (C.metric.mixed p (normal I g t p) (X p) (F b p)) (F a p) +
        g p (C.acceleration p) (F a p) * C.second p (X p) (F b p) -
        g p (C.acceleration p) (F b p) * C.second p (X p) (F a p)) := by
  have hg := C.metric.toSmoothMetric
  have hs (q) (hq : q ∈ O) (i : Fin 3) : C.metric.vectorDerivative (F i) q (S q) =
      (φ q * g q (C.acceleration q) (F i q)) • normal I g t q := by
    rw [hφ q hq,map_smul,h.fermi q hq,smul_smul]
  have h₁ := pair_deriv hg (cov_smooth C.atlas hg h.isOpen hX (h.smooth b)) (h.smooth a) hp (S p)
  have h₂ := pair_constant hg h.isOpen (cov_smooth C.atlas hg h.isOpen hS (h.smooth b))
    (h.smooth a) (c := 0) (fun q hq => by
      change g q (C.metric.vectorDerivative (F b) q (S q)) (F a q) = 0
      rw [hs q hq,map_smul,_root_.smul_apply,h.adapted q hq,smul_zero]) hp (X p)
  have h₃ := congrArg (fun v => g p v (F a p))
    (mixed_commutator C.atlas hg h.isOpen hp hS hX (h.smooth b))
  have h₄ : g p (cov hg S (F b) p) (C.metric.vectorDerivative (F a) p (X p)) =
      φ p * g p (C.acceleration p) (F b p) * C.second p (X p) (F a p) := by
    change g p (C.metric.vectorDerivative (F b) p (S p)) _ = _
    rw [hs p hp,map_smul,_root_.smul_apply,C.metric.symm p (normal I g t p),h.normal_part hp,
      smul_eq_mul]
  have h₅ : g p (cov hg X (F b) p) (C.metric.vectorDerivative (F a) p (S p)) =
      φ p * g p (C.acceleration p) (F a p) * C.second p (X p) (F b p) := by
    rw [hs p hp,map_smul,smul_eq_mul]
    exact congrArg _ (h.normal_part hp (X p) b)
  rw [hφ p hp,mixed_smul,map_smul,_root_.smul_apply,smul_eq_mul,map_sub,map_sub,
    _root_.sub_apply,_root_.sub_apply] at h₃
  change mvfderiv I (fun q => g q (cov hg X (F b) q) (F a q)) p (S p) -
    g p (cov hg (mlieBracket I S X) (F b) p) (F a p) = _
  change _ = g p (cov hg S (cov hg X (F b)) p) (F a p) + _ at h₁
  change g p (cov hg X (cov hg S (F b)) p) (F a p) + _ = 0 at h₂
  rw [h₅] at h₁
  rw [h₄] at h₂
  rw [h₁]
  linarith

/-- The Lie derivative `(L_T Γ)(X) = T(Γ(X)) - Γ([T,X])`. -/
theorem lie_derivative (hX : VectorSmoothOn I X O) (hp : p ∈ O) (a b : Fin 3) :
    mvfderiv I (fun q => form C F q (X q) a b) p (normal I g t p) -
        form C F p (mlieBracket I (normal I g t) X p) a b =
      g p (C.metric.mixed p (normal I g t p) (X p) (F b p)) (F a p) +
        g p (C.acceleration p) (F a p) * C.second p (X p) (F b p) -
        g p (C.acceleration p) (F b p) * C.second p (X p) (F a p) := by
  have ht := h.transport (φ := fun _ => 1) (normal_smooth C O) hX (fun _ _ => (one_smul ℝ _).symm)
    hp a b
  rwa [one_mul] at ht

end FermiFrame
end Curvature.Coulomb.Transport
