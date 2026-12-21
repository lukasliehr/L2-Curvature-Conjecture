import Curvature.DivCurl.Recovery.Control
import Curvature.DivCurl.Recovery.Commute

/-!
# Starting the intrinsic induction

The single bound in `st:a21-intrinsic-recovery:bounds` controls the
zeroth curvature, the initial second-form norms and the restrictions
of every ambient jet. The numerical constant is chosen independently
of every carrier, cover, embedding and cutoff sequence.
-/

open Filter MeasureTheory Module Set Manifold
open scoped ENNReal ContDiff Manifold
noncomputable section

namespace Curvature.DivCurl.MaximalVacuum
open Tensor Tensor.WeightedContractions Recovery.Commute
open Harmonic (X)

universe u v
local notation "b₀" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "I" => 𝓘(ℝ,X)
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
    {M : Type u} {Y : Type*} [TopologicalSpace M] [TopologicalSpace Y]
    [ChartedSpace X M] [ChartedSpace K Y] [FiniteDimensional ℝ F]
    [IsManifold I ∞ M] [IsManifold J ∞ Y]
    {g : BilinearField J Y} {j : M → Y} {T : ∀ p : M, TangentSpace J (j p)}
    {o : TimeOrientation J g} (h : MaximalVacuum (E := X) g j T o)
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]


variable {m n : ℕ} {r S N B L D : ℝ}

theorem JetControl.enlarge {h : MaximalVacuum (E := X) g j T o} (hk : h.JetControl n L)
    (hn : m ≤ n) (hL : L ≤ D) : h.JetControl m D :=
  ⟨hk.nonneg.trans hL,fun i hi => (hk.two i (hi.trans hn)).trans (ENNReal.ofReal_le_ofReal hL),
    fun i hi => (hk.four i (hi.trans hn)).trans (ENNReal.ofReal_le_ofReal hL),
    fun i hi => (hk.six i (hi.trans hn)).trans (ENNReal.ofReal_le_ofReal hL),
    fun i hi p => (hk.sup i (hi.trans_le hn) p).trans hL⟩

theorem AmbientControl.enlarge {h : MaximalVacuum (E := X) g j T o}
    (hu : h.AmbientControl n L) (hn : m ≤ n) (hL : L ≤ D) : h.AmbientControl m D :=
  ⟨hu.nonneg.trans hL,fun i hi => (hu.two i (hi.trans hn)).trans (ENNReal.ofReal_le_ofReal hL),
    fun i hi => (hu.four i (hi.trans_le hn)).trans (ENNReal.ofReal_le_ofReal hL)⟩

def startCost (m : ℕ) (r S N B : ℝ) : ℝ :=
  max 1 (max (max (3 * B) (Real.sqrt B))
    (max (S * Real.sqrt N * (B + r ^ (-(1/4:ℝ)) * (1+B)))
      (max (2^(4+m) * B) (∑ i ∈ Finset.range m, ambientCost i r S N B))))

theorem one_le_startCost (m : ℕ) (r S N B : ℝ) : 1 ≤ startCost m r S N B :=
  le_max_left _ _

def inputSize (m : ℕ) : ℝ≥0∞ :=
  h.spatial.tensorLp b₀ 2 univ h.dkTensor + h.spatial.tensorLp b₀ 4 univ h.kTensor ^ 2 +
    ∑ i ∈ Finset.range (m+1), h.WSize b₀ i 2

theorem input_components (hs : h.inputSize m ≤ ENNReal.ofReal B) :
    h.spatial.tensorLp b₀ 2 univ h.dkTensor ≤ ENNReal.ofReal B ∧
    h.spatial.tensorLp b₀ 4 univ h.kTensor ^ 2 ≤ ENNReal.ofReal B ∧
    ∀ i ≤ m, h.WSize b₀ i 2 ≤ ENNReal.ofReal B := by
  refine ⟨(le_self_add.trans le_self_add).trans hs, (le_add_self.trans le_self_add).trans hs,
    fun i hi => ?_⟩
  exact (Finset.single_le_sum_of_canonicallyOrdered (f := fun a => h.WSize b₀ a 2)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))).trans (le_add_self.trans hs)

variable [T2Space M] {ι : Type v} {p : ι → M}
    (cover : Sequence.ControlledCover.{u,0,0,v} h.spatial r S N p)
    (c : h.spatial.CutoffSequence)

include cover c in
theorem start (hB : 0 ≤ B) (hs : h.inputSize m ≤ ENNReal.ofReal B) :
    let A := startCost m r S N B
    h.JetControl 0 A ∧ h.AmbientControl m A ∧
      h.spatial.tensorLp b₀ 2 univ (h.spatial.jetTensor 0) ≤ ENNReal.ofReal A := by
  intro A
  obtain ⟨h₂,h₄,hw⟩ := h.input_components hs
  have ha : 0 ≤ A := zero_le_one.trans (one_le_startCost _ _ _ _ _)
  have he : 3 * B ≤ A := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hb : B ≤ A := le_trans (by linarith : B ≤ 3 * B) he
  have hdk : h.spatial.tensorLp b₀ 2 univ (covariantDerivative Initial.basis
      h.spatial.toSmoothMetric (ofFormField h.k)) ≤ ENNReal.ofReal B := by
    rw [← dk_eq h,IsRiemannian.covJets_succ,IsRiemannian.covJets_zero] at h₂
    exact h₂
  have h₆ := Recovery.initial_six cover (h.k_smooth Initial.basis) hB hdk h₄
  have ht := h.gauss_l2 b₀
  refine ⟨⟨ha,?_,?_,?_,by simp⟩,⟨ha,?_,?_⟩,?_⟩
  · intro i hi
    obtain rfl := Nat.eq_zero_of_le_zero hi
    rw [← dk_eq h,IsRiemannian.tensorLp,h.spatial.scalarLp_univ] at h₂
    exact h₂.trans (ENNReal.ofReal_le_ofReal hb)
  · intro i hi
    obtain rfl := Nat.eq_zero_of_le_zero hi
    exact (h.k_four_of_square hB h₄).trans (ENNReal.ofReal_le_ofReal
      ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))))
  · intro i hi
    obtain rfl := Nat.eq_zero_of_le_zero hi
    rw [IsRiemannian.tensorLp,h.spatial.scalarLp_univ] at h₆
    exact h₆.trans (ENNReal.ofReal_le_ofReal
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  · intro i hi
    refine (h.u_l2_of_bound i (hw i hi)).trans (ENNReal.ofReal_le_ofReal ?_)
    have hl : 2^(4+m) * B ≤ A :=
      (le_max_left _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _)))
    exact le_trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (by omega)) hB) hl
  · intro i hi
    have hu := (h.ambient_cutoff cover c i hB (hw i hi.le) (hw _ hi) h₄).2.2
    rw [h.spatial.scalarLp_univ] at hu
    refine hu.trans (ENNReal.ofReal_le_ofReal ?_)
    have hl : (∑ j ∈ Finset.range m, ambientCost j r S N B) ≤ A :=
      (le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _)))
    exact (Finset.single_le_sum (f := fun j => ambientCost j r S N B)
      (fun j _ => zero_le_one.trans (one_le_ambientCost j r S N B))
      (Finset.mem_range.mpr hi)).trans hl
  · refine ht.trans ((add_le_add (hw 0 (Nat.zero_le _)) (mul_le_mul_right h₄ _)).trans ?_)
    apply le_trans _ (ENNReal.ofReal_le_ofReal he)
    rw [show 3 * B = B + 2 * B by ring, ENNReal.ofReal_add hB (by positivity),
      ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat]

end Curvature.DivCurl.MaximalVacuum
