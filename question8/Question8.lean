module

public import Question8Criterion
public import SmallIndependence

@[expose] public section

namespace RobustNorinSun

/-- The optimal universal coefficient for the ratio in Norin--Sun Question 8. -/
theorem question8_coefficient_one : IsGreatest {c : ℝ | UniversalTriangleCoefficient c} 1 :=
  question8_coefficient_one_of_small_independence exists_triangleFree_small_independence

#print axioms question8_coefficient_one

end RobustNorinSun
