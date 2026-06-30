# lean4-autograder-test

This is a repository for testing [lean4-autograder-main](https://github.com/robertylewis/lean4-autograder-main).

The directory [`SFLBasicsTest`](./SFLBasicsTest/) contains the generated solutions from the `Basics` chapter from [sf-in-lean](https://github.com/plclub/sf-in-lean).

The [`SFLBasicsTest/Solution.lean`](./SFLBasicsTest/Solution.lean) contains the solutions that `make lf-solutions` writes into `_out/lf/solutions/lean/LF/Basics.lean` and [`SFLBasicsTest/Student.lean`](./SFLBasicsTest/Student.lean) contains the starter handout that `make lf-student` generates into `_out/lf/student/lean/LF/Basics.lean`.
I have also added `@[autogradedProof pts]` and `@[autogradedDef pts]` to various places.

Here is the "2×2 matrix" of grading one against the other:

| Submission file | Solution file | Logs |
|---|---|---|
| `SFLBasicsTest/Solution.lean` | `SFLBasicsTest/Solution.lean` | [`output/grading_run_Solution_Solution.txt`](./output/grading_run_Solution_Solution.txt)
| `SFLBasicsTest/Solution.lean` | `SFLBasicsTest/Student.lean` | [`output/grading_run_Solution_Student.txt`](./output/grading_run_Solution_Student.txt)
| `SFLBasicsTest/Student.lean` | `SFLBasicsTest/Solution.lean` | [`output/grading_run_Student_Solution.txt`](./output/grading_run_Student_Solution.txt)
| `SFLBasicsTest/Student.lean` | `SFLBasicsTest/Student.lean` | [`output/grading_run_Student_Student.txt`](./output/grading_run_Student_Student.txt)

> The outputs can be generated using [`test_matrix.sh`](./test_matrix.sh)

To summarize the outputs:

I expected that whether or not the solutions file contains sorries in definitions, it wouldn't have an effect on grading, however this was not the case, as can be see in [`output/grading_run_Solution_Student.txt`](./output/grading_run_Solution_Student.txt):
```
MyBool.nandb:
  failed (0 points)
  Not found to be equal
```
If the file provided as the solution contains a sorry in a definition, the student's correct implementation is considered "not equal".
This means that `@[autogradedDef pts]` is only useful for grading definitions up to definitional equality, which is too strict of a requirement in my opinion.

Similarly, as observed in [`output/grading_run_Student_Student.txt`](./output/grading_run_Student_Student.txt), if both the solution and the student file have a graded definition with only a sorry in it, the definition gets full marks:

```
MyBool.nandb:
  passed (1 points)
  Passed all tests
```

This is of course a non-issue if we just grade against a fully filled in solution file.

## MyBoolProblem

To investigate lean4-autograder more thoroughly, I tried to see if it can detect changes to definitions that are not supposed to be changed by the student.

For this, I wrote [`MyBoolProblem/Submission.lean`](./MyBoolProblem/Submission.lean) and [`MyBoolProblem/Solution.lean`](./MyBoolProblem/Solution.lean) where the submission has had a new constructor `maybe` added to `MyBool` -- a type that the student is not supposed to modify.
Grading the submission against the solution, i.e. running `lake exe autograder --local MyBoolProblem/Submission.lean MyBoolProblem/Solution.lean` prints out

```
nandb:
  passed (1 points)
  Passed all tests

nandb_test1:
  passed (1 points)
  Passed all tests
```

I believe neither `nandb` nor `nandb_test1` should have passed because the definition was altered.

> In addition, lean4-autograder doesn't detect if reducibility attributes have been removed, but this is a lesser issue.
