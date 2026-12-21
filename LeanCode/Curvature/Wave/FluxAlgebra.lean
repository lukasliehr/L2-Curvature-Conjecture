import Curvature.Wave.FluxAlgebra.Tilted

/-!
# Algebra of spacelike and null flux

Lemma 18.15 (`sc:wave:flux-algebra`). See `future_pair` and
`future_pair_strict` for (0), `frame_flux` for (1), `tilted_flux`
for (2) and `null_flux` for (3). Write the positive spatial dimension
as `k+1`. Every transverse sum is over `Fin k`, including `k = 0`.
All identities apply to arbitrary covectors, hence also the differential
of any locally C¹ scalar at the point.
-/

open Matrix Module
open scoped Matrix
noncomputable section

namespace Curvature.Wave.CoordinateMetric

variable {k : ℕ} {G : Mat (k+2)} {X N L : Vec (k+2)}
    {b : Basis (Fin (k+2)) ℝ (Vec (k+2))}

def transverse (b : Basis (Fin (k+2)) ℝ (Vec (k+2))) (A : Vec (k+2)) :=
  ∑ j : Fin k, (A ⬝ᵥ b j.succ.succ) ^ 2

theorem frame_flux (h : Lorentz G) (hb : Frame G b) (hx : b 0 = X)
    (hn : b (0 : Fin (k+1)).succ = N) (A : Vec (k+2)) :
    pair (stress G A) X X =
      ((A ⬝ᵥ X)^2 + (A ⬝ᵥ N)^2 + transverse b A) / 2 ∧
    pair (stress G A) X X = covectorSq G X A / 2 ∧
    pair (stress G A) (X + N) X =
      ((A ⬝ᵥ (X+N))^2 + transverse b A) / 2 := by
  have hu : pair G X X = -1 := by rw [← hx]; simpa using hb 0 0
  have ho : pair G N X = 0 := by rw [← hx,← hn]; simp [hb _ _]
  have he := energy_eq hu A
  have ht := he
  rw [covectorSq_frame h hb hx,Fin.sum_univ_succ,Fin.sum_univ_succ,hx,hn,
    ← add_assoc,← transverse] at ht
  refine ⟨ht,he,?_⟩
  rw [map_add,LinearMap.add_apply,ht,stress_apply,ho,dotProduct_add]
  ring

theorem null_flux_in_frame (h : Lorentz G) (hb : Frame G b) (hx : b 0 = X)
    (hn : b (0 : Fin (k+1)).succ = N) {κ : ℝ} (hk : 0 < κ)
    (he : L = κ • (X+N)) (A : Vec (k+2)) :
    pair (stress G A) L X =
      κ / 2 * ((A ⬝ᵥ (X+N))^2 + transverse b A) ∧ 0 ≤ pair (stress G A) L X := by
  rw [he,map_smul,LinearMap.smul_apply,smul_eq_mul,(frame_flux h hb hx hn A).2.2]
  have ht : 0 ≤ transverse b A := Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact ⟨by ring,by positivity⟩

theorem null_flux (h : Lorentz G) (hs : Spacelike G) (hx : Future G X)
    (hu : pair G X X = -1) (hl : Future G L) (hn : pair G L L = 0) :
    let κ := -pair G L X
    0 < κ ∧ ∃ N : Vec (k+2), pair G N N = 1 ∧ pair G X N = 0 ∧ L = κ • (X+N) ∧
      ∃ b : Basis (Fin (k+2)) ℝ (Vec (k+2)), b 0 = X ∧ b (0 : Fin (k+1)).succ = N ∧
        Frame G b ∧ ∀ A, pair (stress G A) L X =
          κ / 2 * ((A ⬝ᵥ (X+N))^2 + transverse b A) ∧ 0 ≤ pair (stress G A) L X := by
  let κ := -pair G L X
  have hk : 0 < κ := neg_pos.mpr
    (future_pair_strict h hs hl hx (.inr (hu.trans_lt neg_one_lt_zero)))
  let N := κ⁻¹ • project G X L
  have hN : pair G N N = 1 := by
    simp only [N,map_smul,LinearMap.smul_apply,smul_eq_mul,project_pair h hu,hn,zero_add]
    rw [← sq,← neg_sq (pair G L X)]
    change κ⁻¹ * (κ⁻¹ * κ^2) = 1
    field_simp
  have ho : pair G X N = 0 := by
    rw [pair_swap h.symm]
    simp [N,project_orthogonal hu]
  have he : L = κ • (X+N) := by
    rw [smul_add,show N = _ from rfl,smul_inv_smul₀ hk.ne',project]
    unfold κ
    rw [neg_smul]
    abel
  obtain ⟨e,he₀,he₁,hf⟩ := adapted_normal h hu hN ho (0 : Fin (k+1))
  exact ⟨hk,N,hN,ho,he,e,he₀,he₁,hf,null_flux_in_frame h hf he₀ he₁ hk he⟩

end Curvature.Wave.CoordinateMetric
