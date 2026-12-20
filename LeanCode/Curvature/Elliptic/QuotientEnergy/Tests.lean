import Curvature.Elliptic.SpatialLeibniz
import Curvature.Elliptic.DifferenceQuotient.Flux

/-!
# Differentiating the flux equation in the weak sense

Lemma 7.17 (`st:fd007-1:quotient-energy`). All derivatives are moved
using compactly supported tests. In particular no derivative of the
L² scalar source is required.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Distributions Matrix.Norms.Frobenius RealInnerProductSpace

noncomputable section

namespace Curvature.Elliptic.QuotientEnergy

open Sobolev DifferenceQuotient

variable {q : Field Mat} {a b M : ℝ} {k : Index} {U V G F : Field Point} {r : Field ℝ}

def act (q : Field Mat) (v : Field Point) (x : Point) := euclideanOperator (q x) (v x)

def along (k : Index) (r : Field ℝ) (x : Point) : Point := r x • axis k

def Equation (q : Field Mat) (G : Field Point) (r : Field ℝ) (F : Field Point) : Prop :=
  ∀ φ : Test ⊤, (∫ x, ⟪act q G x, classicalGradient φ x⟫) =
    (∫ x, r x * φ x) - ∫ x, ⟪F x, classicalGradient φ x⟫

structure Ellipticity (q : Field Mat) (a b M : ℝ) : Prop where
  smooth : ContDiff ℝ (∞ : ℕ∞ω) q
  symm : ∀ x, (q x).IsSymm
  lower : 0 < a
  order : a ≤ b
  nonneg : 0 ≤ M
  bounds : ∀ x (v : Point), a * ‖v‖ ^ 2 ≤ ⟪euclideanOperator (q x) v,v⟫ ∧
    ⟪euclideanOperator (q x) v,v⟫ ≤ b * ‖v‖ ^ 2
  partial_bound : ∀ i, ∀ᵐ x ∂volume, ‖euclideanOperator (coord i q x)‖ ≤ M

set_option maxHeartbeats 550000 in
private theorem action_measurable (hq : Continuous q) (hg : AEStronglyMeasurable G volume) :
    AEStronglyMeasurable (act q G) volume := by
  have hc : Continuous (fun p : Point × Point => euclideanOperator (q p.1) p.2) :=
    (matrixAction 3).continuous₂.comp ((hq.comp continuous_fst).prodMk continuous_snd)
  have h := hc.comp_aestronglyMeasurable (continuous_id.aestronglyMeasurable.prodMk hg)
  exact h

theorem mem_action (h : Ellipticity q a b M) (hg : MemLp G 2 volume) :
    MemLp (act q G) 2 volume := by
  refine hg.of_le_mul (c := b) ?_ (.of_forall fun x =>
    matrix_bound (h.symm x) h.lower h.order (h.bounds x) _)
  exact action_measurable h.smooth.continuous hg.1

theorem mem_partial_action (h : Ellipticity q a b M) (hg : MemLp G 2 volume) (k : Index) :
    MemLp (act (coord k q) G) 2 volume := by
  refine hg.of_le_mul (c := M) ?_ ((h.partial_bound k).mono fun x hx =>
    (euclideanOperator _).le_of_opNorm_le hx (G x))
  exact action_measurable (coord_smooth h.smooth k).continuous hg.1

theorem mem_along (k : Index) (hr : MemLp r 2 volume) : MemLp (along k r) 2 volume := by
  exact hr.of_le (hr.1.smul aestronglyMeasurable_const)
    (.of_forall fun _ => by simp [along, norm_smul])

theorem along_inner (k : Index) (r : Field ℝ) (x : Point) (v : Point) :
    ⟪along k r x, v⟫ = r x * v k := by
  rw [along, real_inner_smul_left, axis, EuclideanSpace.inner_single_left]
  simp

theorem pair_integrable (hu : MemLp U 2 volume) (hv : MemLp V 2 volume) :
    Integrable (fun x => ⟪U x,V x⟫) volume := by
  refine (L2.integrable_inner (𝕜 := ℝ) (hu.toLp _) (hv.toLp _)).congr ?_
  filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with x hx hy
  rw [hx,hy]

theorem pair_class (hu : MemLp U 2 volume) (hv : MemLp V 2 volume) :
    (∫ x, ⟪U x,V x⟫) = ⟪hu.toLp _, hv.toLp _⟫ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with x hx hy
  rw [hx,hy]

theorem pair_add (hu : MemLp U 2 volume) (hv : MemLp V 2 volume)
    (hg : MemLp G 2 volume) :
    (∫ x, ⟪(U+V) x,G x⟫) = (∫ x, ⟪U x,G x⟫) + ∫ x, ⟪V x,G x⟫ := by
  simp only [Pi.add_apply, inner_add_left]
  exact integral_add (pair_integrable hu hg) (pair_integrable hv hg)

theorem pair_test (hu : LocallyIntegrableOn U univ volume) (φ : Test ⊤) :
    (∫ x, ⟪U x, classicalGradient φ x⟫) =
      ∑ i : Index, ∫ x, testD [axis i] φ x * U x i := by
  have he (x : Point) : ⟪U x, classicalGradient φ x⟫ =
      ∑ i : Index, testD [axis i] φ x * U x i := by
    rw [real_inner_comm, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.inner_apply, testD_cons, testD_nil]
    rfl
  simp_rw [he]
  refine integral_finsetSum _ fun i _ => ?_
  exact integrable_test_smul (Ω := ⊤)
    ((EuclideanSpace.proj i : Point →L[ℝ] ℝ).locallyIntegrableOn_comp hu) (testD [axis i] φ)

theorem differentiated_pair (hd : Partial ⊤ k U V) (φ : Test ⊤) :
    (∫ x, ⟪V x, classicalGradient φ x⟫) =
      -(∫ x, ⟪U x, classicalGradient (testD [axis k] φ) x⟫) := by
  rw [pair_test hd.target, pair_test hd.source, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := (hd.postcomp (EuclideanSpace.proj i)).equation (testD [axis i] φ)
  rw [← testD_append, testD_perm (show ([axis k] ++ [axis i]).Perm
    ([axis i] ++ [axis k]) from List.perm_append_comm), testD_append] at h
  simp only [List.length_singleton, pow_one, neg_smul, one_smul] at h
  exact h

theorem differentiated_tests (h : Ellipticity q a b M) (hg : MemLp G 2 volume)
    (hr : MemLp r 2 volume) (he : Equation q G r F)
    {D J : Field Point} (hd : MemLp D 2 volume) (hj : MemLp J 2 volume)
    (hG : Partial ⊤ k G D) (hF : Partial ⊤ k F J) (φ : Test ⊤) :
    (∫ x, ⟪(act q D + (J + act (coord k q) G) + along k r) x, classicalGradient φ x⟫) = 0 := by
  have ha : Partial ⊤ k (act q G) (act q D + act (coord k q) G) :=
    spatial_first (V:=Mat) (W:=Point) (Z:=Point) (a:=q) (matrixAction 3) h.smooth hG
  have h₁ := differentiated_pair ha φ
  have h₂ := differentiated_pair hF φ
  have h₃ : (∫ x, ⟪along k r x, classicalGradient φ x⟫) =
      ∫ x, r x * testD [axis k] φ x := by
    apply integral_congr_ae
    filter_upwards with x
    rw [along_inner, testD_cons, testD_nil]
    rfl
  have hq := mem_action h hd
  have hq' := mem_partial_action h hg k
  have hφ := Homogeneous.gradient_mem φ
  rw [pair_add hq hq' hφ, he] at h₁
  rw [pair_add (hq.add (hj.add hq')) (mem_along k hr) hφ, h₃,
    pair_add hq (hj.add hq') hφ, pair_add hj hq' hφ]
  linarith

end Curvature.Elliptic.QuotientEnergy
