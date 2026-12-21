import Curvature.Sequence.Bundle.Tensorial.Linear

/-!
# Pointwise dependence in one tangent slot

On a smaller open set expand the chosen field in the smooth frame
of a tangent bundle trivialization. The coefficients in this expansion
can be pulled out of the derivative by linearity over smooth functions.
This uses only smooth sections in the definition of regularity.

See `st:sequence:bundle-setting`.
-/

open Filter Module Set IsManifold Bundle FiberBundle Function
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Sequence.Bundle

variable {E M A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    {V : M → Type*} [TopologicalSpace (TotalSpace A V)]
    [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
    [FiberBundle A V] [VectorBundle ℝ A V]
    [IsManifold 𝓘(ℝ,E) ∞ M] [FiniteDimensional ℝ E]
    {i : ℕ} {p : M} {O : Set M} {g : BilinearField 𝓘(ℝ,E) M}
    {U : Field E V i} {Y : Fin i → Vector E M} {X Z : Vector E M}
    (hg : SmoothMetric 𝓘(ℝ,E) g) (D : CovariantDerivative 𝓘(ℝ,E) A V)

local notation "I" => 𝓘(ℝ,E)

theorem rate_eq_of_eqOn (hU : Regular A ∞ O U) (ho : IsOpen O) (hp : p ∈ O)
    (u : TangentSpace I p) (hY : ∀ j, ContMDiffOn I (I).tangent ∞ (T% (Y j)) O)
    (j : Fin i) (hX : ContMDiffOn I (I).tangent ∞ (T% X) O)
    (hZ : ContMDiffOn I (I).tangent ∞ (T% Z) O) (he : ∀ q ∈ O, X q = Z q) :
    rate hg D U p u (update Y j X) = rate hg D U p u (update Y j Z) := by
  classical
  let f := fun q => if q ∈ O then (1:ℝ) else 0
  have hf : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ f O :=
    (contMDiffOn_const (c := (1:ℝ))).congr (fun _ hq => if_pos hq)
  have he' : f • X = f • Z := by
    funext q
    by_cases hq : q ∈ O
    · simp only [Pi.smul_apply',he q hq]
    · simp [f,hq]
  have hv := congrArg (fun W => rate hg D U p u (update Y j W)) he'
  rw [rate_smul hg D hU ho hp u hY j hf hX,rate_smul hg D hU ho hp u hY j hf hZ,
    show f p = 1 from if_pos hp,one_smul,one_smul] at hv
  exact hv

theorem rate_sum (hU : Regular A ∞ O U) (ho : IsOpen O) (hp : p ∈ O)
    (u : TangentSpace I p) (hY : ∀ j, ContMDiffOn I (I).tangent ∞ (T% (Y j)) O)
    (j : Fin i) {ι : Type*} (s : Finset ι) (W : ι → Vector E M)
    (hW : ∀ k, ContMDiffOn I (I).tangent ∞ (T% (W k)) O) :
    rate hg D U p u (update Y j (fun q => ∑ k ∈ s, W k q)) =
      ∑ k ∈ s, rate hg D U p u (update Y j (W k)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hz : ContMDiffOn I (I).tangent ∞ (T% (0 : Vector E M)) O :=
      (contMDiff_zeroSection ℝ (TangentSpace I)).contMDiffOn
    have hh := rate_smul hg D hU ho hp u hY j
      (contMDiffOn_const (c := (0:ℝ))) hz
    rw [smul_zero,zero_smul] at hh
    simp only [Finset.sum_empty]
    exact hh
  | insert k s hk ih =>
    have hs : ContMDiffOn I (I).tangent ∞ (T% (fun q => ∑ l ∈ s, W l q)) O :=
      ContMDiffOn.sum_section fun l _ => hW l
    rw [show (fun q => ∑ l ∈ insert k s, W l q) =
        W k + (fun q => ∑ l ∈ s, W l q) from funext fun _ => Finset.sum_insert hk,
      Finset.sum_insert hk,rate_add hg D hU ho hp u hY j (hW k) hs,ih]

theorem rate_slot (hU : Regular A ∞ O U) (ho : IsOpen O) (hp : p ∈ O)
    (u : TangentSpace I p) (hY : ∀ j, ContMDiffOn I (I).tangent ∞ (T% (Y j)) O)
    (j : Fin i) (hX : ContMDiffOn I (I).tangent ∞ (T% X) O)
    (hZ : ContMDiffOn I (I).tangent ∞ (T% Z) O) (he : X p = Z p) :
    rate hg D U p u (update Y j X) = rate hg D U p u (update Y j Z) := by
  let e := trivializationAt E (TangentSpace I) p
  let b := finBasis ℝ E
  let W := O ∩ e.baseSet
  have hw : IsOpen W := ho.inter e.open_baseSet
  have hp' : p ∈ W := ⟨hp,mem_baseSet_trivializationAt E (TangentSpace I) p⟩
  have hU' : Regular A ∞ W U := fun _ h => hU _ (h.trans inter_subset_left)
  have hY' (k) := (hY k).mono (show W ⊆ O from inter_subset_left)
  let v := e.localFrame b
  let a := fun k => e.localFrame_coeff I b k
  have H := e.isLocalFrameOn_localFrame_baseSet I ∞ b
  have hv (k) : ContMDiffOn I (I).tangent ∞ (T% (v k)) W :=
    (H.contMDiffOn k).mono inter_subset_right
  have expand (F : Vector E M) (hF : ContMDiffOn I (I).tangent ∞ (T% F) O) :
      rate hg D U p u (update Y j F) =
        ∑ k, a k p (F p) • rate hg D U p u (update Y j (v k)) := by
    let c := fun k => LinearMap.piApply (a k) F
    have ht := hF.mono (show W ⊆ O from inter_subset_left)
    have hc (k) : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ (c k) W :=
      contMDiffOn_localFrame_coeff (e := e) b hw inter_subset_right ht k
    let Z := fun k => c k • v k
    have hz (k) : ContMDiffOn I (I).tangent ∞ (T% (Z k)) W :=
      (hc k).smul_section (hv k)
    have hs : ContMDiffOn I (I).tangent ∞ (T% (fun q => ∑ k, Z k q)) W :=
      ContMDiffOn.sum_section fun k _ => hz k
    have hh (q : M) (hq : q ∈ W) : F q = ∑ k, Z k q := H.coeff_sum_eq F hq.2
    rw [rate_eq_of_eqOn hg D hU' hw hp' u hY' j ht hs hh,
      rate_sum hg D hU' hw hp' u hY' j Finset.univ Z hz]
    exact Finset.sum_congr rfl fun k _ => rate_smul hg D hU' hw hp' u hY' j (hc k) (hv k)
  rw [expand X hX,expand Z hZ,he]

end Curvature.Sequence.Bundle
