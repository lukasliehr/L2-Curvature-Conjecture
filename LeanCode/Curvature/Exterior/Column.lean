import Curvature.Exterior.Column.Construction
import Curvature.Exterior.Coefficients.Lapse

/-!
# Existence of comparison charts

Lemma 70.6 (`st:fd094-1:comparison`). One dyadic threshold and one
positive amplitude threshold work for every sequence of bounds with
the specified values through order three. The model constants are
chosen independently of the size and inner radius of the exterior
input. Equality on the first max(3,q+2) orders fixes the qth constant.
-/

open Filter Metric Set
noncomputable section

namespace Curvature.Exterior.Column

open Einstein (SpatialVector)
open ModelScales (threshold)
open Coefficients (radius_mono)

variable {Λ K A₃ τ : ℝ} {M : (ℕ → ℝ) → ℕ → ℝ}

def costs (M : (ℕ → ℝ) → ℕ → ℝ) (A : ℕ → ℝ) (q : ℕ) :=
  ((q:ℝ)+1)^4 * M A q

def Depends (M : (ℕ → ℝ) → ℕ → ℝ) : Prop :=
  ∀ A A' m, (∀ i ≤ max 3 (m+2), A i = A' i) → M A m = M A' m

def Available (Λ A₃ τ : ℝ) (M : (ℕ → ℝ) → ℕ → ℝ) : Prop :=
  ∀ K : ℝ, 1 ≤ K → ∀ i : ℕ, 8 ≤ radius i → ∀ A : ℕ → ℝ, A 3 = A₃ →
    ∃ (j₀ : ℕ) (η₀ : ℝ), radius i ≤ radius j₀ ∧ η₀ ∈ Ioc (0:ℝ) 1 ∧
      ∀ p : Parameters, p.Λ = Λ → p.K = K → p.jIn = i → (∀ l ≤ 3, p.A l = A l) →
      ∀ (η : ℝ) (f : Fields), Input p η f → η ≤ η₀ →
      ∀ j ≥ j₀, ∀ c ∈ buffer (radius j) 0, Nonempty (Comparison p η f j c τ 2 (M p.A))

theorem comparison_charts (hΛ : 1 ≤ Λ) (h₃ : 0 ≤ A₃) :
    ∃ (τ : ℝ) (M : (ℕ → ℝ) → ℕ → ℝ),
      0 < τ ∧ (∀ A q, 0 < M A q) ∧ Depends M ∧ Available Λ A₃ τ M := by
  obtain ⟨τ,M,ht,hM,he,H⟩ := ModelData.model hΛ h₃
  refine ⟨τ,costs M,ht,fun A q => mul_pos (by positivity) (hM A q),?_,?_⟩
  · intro A A' m h
    rw [costs,costs,he _ _ _ h]
  intro K hK i hi A hA
  obtain ⟨hε,j₀,hj₀,hscale⟩ := ModelScales.choose hK delta_mem (hM A 0) (hM A 1) ht hi
  have hr := (le_max_left _ _).trans hj₀
  refine ⟨j₀,_,hr,hε,?_⟩
  intro p h₁ h₂ h₀ h η f d hη j hj c hc
  have hj' : radius p.jIn ≤ radius j := h₀.symm ▸ hr.trans (radius_mono hj)
  have he₀ : M p.A 0 = M A 0 := he _ _ _ (fun l hl => h l (by omega))
  have he₁ : M p.A 1 = M A 1 := he _ _ _ (fun l hl => h l (by omega))
  have hb : ModelScales.Bounds p.K delta (M p.A 0) (M p.A 1) τ (radius j)
      η f.S (f.amplitude j) := by
    rw [h₂,he₀,he₁]
    exact hscale _ (radius_mono hj) _ ⟨d.small.1,hη⟩ _ ⟨d.geometry.duration,d.time⟩ _
      ⟨d.amplitude_nonneg _,by rw [← h₂]; exact d.amplitude_le _⟩
  obtain ⟨V,G,dev,e⟩ := H p h₁ ((h 3 le_rfl).trans hA) η f d j hj' c hc hb.amplitude
  exact construct d dev e (hM p.A) hb hj' hc ht

end Curvature.Exterior.Column
